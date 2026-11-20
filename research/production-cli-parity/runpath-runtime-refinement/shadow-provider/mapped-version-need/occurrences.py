"""Compare two-original cyclic substitutions and address-vs-file symbol observations."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser()
for name in ["versions", "editor", "work", "qemu", "sysroot"]:
    parser.add_argument("--" + name, type=Path, required=True)
args = parser.parse_args()
args.work.mkdir(exist_ok=False)
(args.work / "a").symlink_to(args.versions.resolve() / "a")
digest = lambda data: hashlib.sha256(data).hexdigest()

def guest(path):
    return subprocess.run([args.qemu, "-L", args.sysroot, path], capture_output=True).returncode

def run(case, data, flags, witness=None):
    src = args.work / case
    dst = args.work / (case + ".out")
    src.write_bytes(data)
    src.chmod(0o755)
    sentinel = b"pre-existing destination"
    dst.write_bytes(sentinel)
    dst.chmod(0o755)
    proc = subprocess.run([args.editor, *flags, "--output", dst, src], capture_output=True)
    assert src.read_bytes() == data
    out = dst.read_bytes()
    result = dict(case=case, source=digest(data), source_guest=guest(src), status=proc.returncode,
                  stderr=proc.stderr.decode(), output=digest(out), sentinel=out == sentinel)
    if proc.returncode == 0:
        result["target_guest"] = guest(dst)
    if witness is not None:
        result["exact_witness"] = out == witness
    return result

rename = ["--replace-needed", "libchoice.so", "other.so"]
results = []
for kind in ["absent", "count-one"]:
    data = bytearray((args.versions / kind).read_bytes())
    for offset, old in [(0x3f94,31),(0x6f94,42)]:
        struct.pack_into("<II", data, offset, 1, old)
    witness = data.copy()
    for offset, new in [(0x3f58,31),(0x6f58,42),(0x3f98,8),(0x6f98,8)]:
        struct.pack_into("<I", witness, offset, new)
    if kind == "count-one":
        struct.pack_into("<I", witness, 0x55a4, 42)
    results.append(run("cycle-" + kind, data, rename + ["--replace-needed", "other.so", "libchoice.so"], witness))

for selected in [True, False]:
    for object_probe in [True, False]:
        data = bytearray((args.versions / "count-one").read_bytes())
        struct.pack_into("<II", data, 52 + 3*32 + 16, 0x680, 0x680)
        struct.pack_into("<III", data, 0x42a0, 0x85a0, 0x55a0 if selected else 0x15a0, 16)
        struct.pack_into("<IIBBH", data, 0x4078, 0x85a4, 4, 0x11, 0, 9)
        if object_probe:
            # _start already calls/pops current address in ebx; exit with the object's first byte.
            data[0x2026:0x2034] = bytes.fromhex("0f b6 9b 7f f5 ff ff b8 01 00 00 00 cd 80")
        case = ("same-" if selected else "shadow-") + ("object" if object_probe else "provider")
        results.append(run(case, data, rename))
print(json.dumps(dict(editor=digest(args.editor.read_bytes()), cases=results), indent=2))
