"""Distinguish first-row observations from the effective s390x guest loader flag."""
import argparse
import hashlib
import json
import struct
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for key in ("editor", "guest_cases", "qemu", "loader", "work"):
    parser.add_argument("--" + key.replace("_", "-"), type=Path, required=True)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir()
cases = args.guest_cases.resolve()
source = (cases / "candidate-flag-first/libz.so.1").read_bytes()
flag = 0x6ffffffb

def program_rows(data):
    assert data[4:6] == bytes([2, 2])
    phoff, = struct.unpack_from(">Q", data, 32)
    stride, count = struct.unpack_from(">HH", data, 54)
    headers = [struct.unpack_from(">IIQQQQQQ", data, phoff + i * stride) for i in range(count)]
    dynamic, = [header for header in headers if header[0] == 2]
    start, size = dynamic[2], dynamic[5]
    rows = list(struct.iter_unpack(">QQ", data[start:start + size]))
    term = next(i for i, row in enumerate(rows) if row[0] == 0)
    return start, rows[:term], rows[term:]

start, active, tail = program_rows(source)
assert active[-1] == (flag, 0x800) and tail[:2] == [(0, 0), (0, 0)]
term = len(active)

def flags(file):
    _, rows, _ = program_rows(file.read_bytes())
    return [value for tag, value in rows if tag == flag]

def load(libdir):
    argv = [args.qemu, "-L", cases / "root", args.loader, "--inhibit-cache", "--library-path"]
    def trial(paths):
        p = subprocess.run([*argv, paths, cases / "client"], capture_output=True)
        if p.returncode:
            assert p.returncode == 127 and b"libc.so.6" in p.stderr
        return p.returncode
    return [trial(str(libdir)), trial(str(libdir) + ":" + str(args.loader.parent))]

result = {"editor_sha256": hashlib.sha256(args.editor.read_bytes()).hexdigest(),
          "source_sha256": hashlib.sha256(source).hexdigest(), "cases": []}
for label, pair in [("both clear", (0, 0)), ("first set", (0x800, 0)), ("last set", (0, 0x800))]:
    directory = work / label
    edited = directory / "edited"
    edited.mkdir(parents=True)
    src = directory / "libz.so.1"
    dest = edited / src.name
    data = bytearray(source)
    for i, value in enumerate(pair):
        struct.pack_into(">QQ", data, start + 16*(term - 1 + i), flag, value)
    src.write_bytes(data)
    before = load(directory)
    p = subprocess.run([args.editor, "--no-default-lib", "--output", dest, src], capture_output=True)
    record = {"original_rows": flags(src), "original_default_and_explicit": before, "edit": p.returncode}
    if p.returncode == 0:
        record.update(output_rows=flags(dest), output_default_and_explicit=load(edited))
    result["cases"].append(record)
print(json.dumps(result, indent=2))
