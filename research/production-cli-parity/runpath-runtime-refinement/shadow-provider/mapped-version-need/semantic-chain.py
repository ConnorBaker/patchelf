"""Vary only the placement/meaning of a stable alternate relative GNU chain."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("versions", "work", "editor", "qemu", "sysroot"):
    p.add_argument("--" + name, type=Path, required=True)
a = p.parse_args()
a.work.mkdir(exist_ok=False)
(a.work / "a").symlink_to(a.versions.resolve() / "a")
base = (a.versions / "count-one").read_bytes()
cases = []
for label in ["equal", "gap", "move-aux", "flags", "hash", "other", "provider", "later", "invalid-link"]:
    data = bytearray(base)
    struct.pack_into("<II", data, 52 + 3 * 32 + 16, 0x680, 0x680)
    struct.pack_into("<8I", data, 52 + 9 * 32, 4, 0x5890, 0x8590, 0x8590, 32, 32, 4, 4)
    struct.pack_into("<III4s", data, 0x5590, 4, 16, 0x1234, b"ABC\0")
    data[0x55b4:0x55c4] = data[0x55b0:0x55c0]
    data[0x55b0:0x55b4] = b"src!"
    struct.pack_into("<I", data, 0x55a8, 20)
    data[0x5600:0x5624] = data[0x55a0:0x55c4]
    struct.pack_into("<I", data, 0x5604, 42)
    if label != "equal":
        data[0x5610:0x5614] = b"dst!"
    if label == "move-aux":
        data[0x5618:0x5628] = data[0x5614:0x5624]
        data[0x5610:0x5618] = b"ignored!"
        struct.pack_into("<I", data, 0x5608, 24)
    elif label == "later":
        data[0x5680:0x56a4] = data[0x5600:0x5624]
        data[0x5614] ^= 1
    elif label == "invalid-link":
        struct.pack_into("<I", data, 0x560c, 2)
    elif label in ("flags", "hash", "other", "provider"):
        data[{"flags":0x5618, "hash":0x5614, "other":0x561b, "provider":0x5604}[label]] ^= 1
    src, dest = [a.work / (label + suffix) for suffix in (".in", ".out")]
    src.write_bytes(data)
    src.chmod(0o755)
    sentinel = b"existing output"
    dest.write_bytes(sentinel)
    dest.chmod(0o755)
    run = subprocess.run([a.editor, "--replace-needed", "libchoice.so", "other.so",
                          "--output", dest, src], capture_output=True)
    assert data == src.read_bytes()
    def guest(f):
        return subprocess.run([a.qemu, "-L", a.sysroot, f], capture_output=True).returncode
    row = dict(label=label, source=guest(src), status=run.returncode, error=run.stderr.decode(),
               preserved=dest.read_bytes() == sentinel)
    if run.returncode == 0:
        out = dest.read_bytes()
        row.update(guest=guest(dest), selected=struct.unpack_from("<I", out, 0x6fc8)[0],
                   note_unchanged=data[0x5590:0x55b0] == out[0x5590:0x55b0])
    cases.append(row)
print(json.dumps(cases, indent=2))
