"""Run simultaneous substitution through actual mapped NEEDED and GNU provider consumers."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

p = argparse.ArgumentParser()
for arg in ("editor", "versions", "work", "qemu", "sysroot"):
    p.add_argument("--" + arg, type=Path, required=True)
a = p.parse_args()
a.work.mkdir(exist_ok=False)
shutil.copytree(a.versions / "a", a.work / "a")
for name in ["absent", "count-one", "count-zero"]:
    shutil.copy2(a.versions / name, a.work / name)
provider = a.work / "provider-only"
data = bytearray((a.work / "count-one").read_bytes())
struct.pack_into("<I", data, 0x55a4, 42)
provider.write_bytes(data)
provider.chmod(0o755)

def qemu(f, preload):
    argv = [a.qemu, "-L", a.sysroot]
    if preload:
        argv.extend(["-E", "LD_LIBRARY_PATH=" + str(a.work.resolve() / "a"), "-E", "LD_PRELOAD=" + preload])
    return subprocess.run([*argv, f], capture_output=True).returncode

def observe(f):
    data = f.read_bytes()
    return [struct.unpack_from("<I", data, pos)[0] for pos in (0x3f58, 0x6f58, 0x55a4)]

def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

old, new = b"libchoice.so", b"other.so"
change = (old, new)
back = (new, old)
all_cases = []
for name in ("absent", "count-one", "count-zero"):
    all_cases.extend([(name, "cycle", [change, back], ""), (name, "cycle-reversed", [back, change], ""),
                      (name, "last-wins", [(old, b"missing.so"), change], ""),
                      (name, "last-identity", [change, (old, old)], ""),
                      (name, "irrelevant-bytes", [(b"\xffunused", b"z"), change], "")])
all_cases.extend([("provider-only", "provider-only", [back, (b"missing", b"unused")], "other.so:libchoice.so"),
                  ("provider-only", "two-consumers", [change, back], "other.so:libchoice.so")])
result = []
for name, label, pairs, preload in all_cases:
    src = a.work / name
    out = a.work / (name + "." + label)
    sentinel = b"existing output"
    out.write_bytes(sentinel)
    out.chmod(0o755)
    before = digest(src)
    edit = subprocess.run([a.editor, *(x for pair in pairs for x in (b"--replace-needed", *pair)),
                           "--output", out, src], capture_output=True)
    assert digest(src) == before
    row = dict(source=name, case=label, source_cells=observe(src), source_guest=qemu(src, preload),
               status=edit.returncode, error=edit.stderr.decode(), sentinel=out.read_bytes() == sentinel)
    if edit.returncode == 0:
        row.update(cells=observe(out), guest=qemu(out, preload), unchanged=digest(out)==before, hash=digest(out))
    result.append(row)
print(json.dumps(dict(editor=digest(a.editor), cases=result), sort_keys=True, indent=2))
