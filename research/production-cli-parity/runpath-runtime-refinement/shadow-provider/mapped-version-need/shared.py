"""Compare section and runtime consumers of one physical version-need word."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser()
for arg in ("source", "editor", "qemu", "sysroot", "work"):
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(exist_ok=False)
(work / "a").symlink_to(args.source.resolve().parent / "a")
src = args.source.read_bytes()
assert hashlib.sha256(src).hexdigest() == "7bf3b27d2a055e11924bfaa19464ce1e25d27a96c094db690d151e8463b2e38d"

def guest(file):
    return subprocess.run([args.qemu, "-L", args.sysroot, file], capture_output=True).returncode

def observe(file):
    text = subprocess.check_output(["readelf", "-VW", file]).decode()
    return [line.strip() for line in text.splitlines() if "File:" in line or "Name:" in line]

def output(file, contents):
    file.write_bytes(contents)
    file.chmod(0o755)

rows = []
for label, common in [("disjoint codes", False), ("common code", True)]:
    data = bytearray(src)
    table = struct.unpack_from("<I", data, 32)[0]
    struct.pack_into("<10I", data, table + 9 * 40, 0, 0x6ffffffe, 2, 0x85a0,
                     0x55a0, 32, 1, 1, 4, 0)
    struct.pack_into("<I", data, table + 40 + 20, 58)
    struct.pack_into("<I", data, 0x3f88, 58)
    data[0x1034:0x103a] = b"VER_1\0"
    if common:
        data[0x102a:0x1033] = b"other.so\0"
    source, dest, witness = [work / (label + s) for s in (".src", ".out", ".witness")]
    sentinel = b"existing destination"
    output(source, data)
    output(dest, sentinel)
    run = subprocess.run([args.editor, "--replace-needed", "libchoice.so", "other.so",
                          "--output", dest, source], capture_output=True)
    assert source.read_bytes() == data
    selections = [[i for i in range(58) if data[off + i: off + 58].startswith(b"other.so\0")]
                  for off in (0x1000, 0x5000)]
    for pos, val in [(0x3f58, 31), (0x6f58, 42), (0x55a4, 42)]:
        struct.pack_into("<I", data, pos, val)
    output(witness, data)
    rows.append(dict(label=label, candidates=selections, guest=guest(source), section=observe(source),
                     status=run.returncode, error=run.stderr.decode(), sentinel=dest.read_bytes() == sentinel,
                     witnessed_guest=guest(witness), witnessed_section=observe(witness),
                     output_guest=None if run.returncode else guest(dest),
                     output_section=None if run.returncode else observe(dest)))
print(json.dumps(dict(cases=rows, editor=hashlib.sha256(args.editor.read_bytes()).hexdigest()), indent=2))
