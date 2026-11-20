"""Enroll one source DT_REL operand in the public path-mode change."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("providers", "editor", "qemu", "sysroot", "out"):
    parser.add_argument(name, type=Path)
a = parser.parse_args()
work = a.out.resolve()
work.mkdir(exist_ok=False)
for directory in ("a", "override"):
    shutil.copytree(a.providers / directory, work / directory)
base = (a.providers / "main-rp").read_bytes()
env = {"PATH": "/usr/bin:/bin", "LANG": "C"}

def worlds(path):
    return [subprocess.run([a.qemu, "-L", a.sysroot, *flags, path], env=env,
                           capture_output=True, timeout=30).returncode
            for flags in ([], ["-E", f"LD_LIBRARY_PATH={work}/override"])]

def digest(data):
    return hashlib.sha256(data).hexdigest()

# Offsets and the old RPATH select exactly this generated transitive-mode fixture.
assert digest(base) == "92961e90f82726d91af1a11ed444da7b55a405b43f660a3efef04d81c585450e"
report = {"editor": digest(a.editor.read_bytes()), "source": digest(base), "cases": {}}
for name, address in (("tag", 0xaf5c), ("index", 0xaf60), ("padding", 0xaff0)):
    data = bytearray(base)
    start = 0x3f54 + 14*8
    assert struct.unpack_from("<I", data, start)[0] == 0
    for i,(kind,val) in enumerate(((17,0x8030),(18,8),(19,8),(0,0))):
        struct.pack_into("<II", data, start+8*i, kind, val)
    struct.pack_into("<II", data, 0x1030, address, 8)
    src = work / (name+".input")
    dst = work / (name+".out")
    src.write_bytes(data)
    src.chmod(0o755)
    sentinel = b"pre-existing destination"
    dst.write_bytes(sentinel)
    assert worlds(src) == [35,35]
    op = subprocess.run([a.editor, "--set-rpath", "$ORIGIN/a", "--output", dst, src],
                        env=env, capture_output=True, text=True, timeout=30)
    assert src.read_bytes() == data
    output = dst.read_bytes()
    result = {"input": digest(data), "rc": op.returncode, "error": op.stderr.strip(),
              "untouched": output == sentinel, "before": [35,35]}
    if name == "tag":
        assert op.returncode != 0 and output == sentinel, result
    else:
        assert op.returncode == 0, result
        dst.chmod(0o755)
        result.update(output=digest(output), after=worlds(dst))
        assert result["after"] == [127,88], result
    report["cases"][name] = result
print(json.dumps(report, indent=2))
