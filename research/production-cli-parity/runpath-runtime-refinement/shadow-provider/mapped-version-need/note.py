"""Verify the two actual program-role NOTE observations across an ordinary GNU provider repair."""
import argparse
import json
from pathlib import Path
import struct
import subprocess

p = argparse.ArgumentParser()
for name in ("source", "work", "editor", "qemu", "sysroot", "lake", "lean"):
    p.add_argument("--" + name, type=Path, required=True)
a = p.parse_args()
a.work.mkdir(exist_ok=False)
(a.work / "a").symlink_to(a.source.resolve().parent / "a")

def write(f, data):
    f.write_bytes(data)
    f.chmod(0o755)

def guest(f):
    return subprocess.run([a.qemu, "-L", a.sysroot, f], capture_output=True).returncode

def observe(before, after):
    return subprocess.check_output([a.lake, "env", "lean", "--run", Path(__file__).with_name("NoteChange.lean"),
                                    before, after], cwd=a.lean).decode().strip()

records = []
for covered, nominal in [(False, False), (True, True), (True, False)]:
    label = f"covered-{int(covered)}-nominal-{int(nominal)}"
    data = bytearray(a.source.read_bytes())
    if covered:
        struct.pack_into("<II", data, 52 + 3 * 32 + 16, 0x680, 0x680)
    struct.pack_into("<8I", data, 52 + 9 * 32, 4, 0x5590 if nominal else 0x5890,
                     0x8590, 0x8590, 32, 32, 4, 4)
    struct.pack_into("<III4s", data, 0x5590, 4, 16, 0x1234, b"ABC\0")
    src, out, alternative = [a.work / (label + k) for k in (".source", ".output", ".witness")]
    write(src, data)
    sentinel = b"destination sentinel"
    write(out, sentinel)
    result = subprocess.run([a.editor, "--replace-needed", "libchoice.so", "other.so",
                             "--output", out, src], capture_output=True)
    assert src.read_bytes() == data
    assert data[0x5600:0x5620] == bytes(32)
    data[0x5600:0x5620] = data[0x55a0:0x55c0]
    for pos, val in [(0x3f58, 31), (0x6f58, 42), (0x6fc8, 0x8600), (0x5604, 42)]:
        struct.pack_into("<I", data, pos, val)
    write(alternative, data)
    row = dict(label=label, source=guest(src), status=result.returncode, error=result.stderr.decode(),
               sentinel=out.read_bytes() == sentinel, witness=guest(alternative), witness_notes=observe(src, alternative))
    if result.returncode == 0:
        row.update(edited=guest(out), output_notes=observe(src, out))
    records.append(row)
print(json.dumps(records, indent=2))
