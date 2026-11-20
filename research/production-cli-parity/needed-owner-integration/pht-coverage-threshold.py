"""Vary LOAD coverage of the table on the unchanged repository case 04 fixture."""

import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("source", "current", "prior", "out"):
    parser.add_argument("--" + name, required=True, type=Path)
args = parser.parse_args()
source = args.source.read_bytes()
assert source[:6] == b"\x7fELF\x02\x01"
assert struct.unpack_from("<Q", source, 32)[0] == 64
assert struct.unpack_from("<HH", source, 54) == (56, 1)
assert struct.unpack_from("<I", source, 64)[0] == 1
args.out.mkdir()
rows = {}
for size in (63, 64, 65, 119, 120):
    data = bytearray(source)
    struct.pack_into("<QQ", data, 64 + 32, size, size)
    for route in ("--remove-needed", "remove-needed"):
        for label, tool in (("prior", args.prior), ("current", args.current)):
            path = args.out / f"{size}{route}{label}.elf"
            path.write_bytes(data)
            change = subprocess.run([tool, route, "libfoo.so", path], capture_output=True)
            names = subprocess.run([tool, "print-needed", path], capture_output=True, check=True)
            rows[f"{size}/{route}/{label}"] = {
                "status": change.returncode,
                "diagnostic": change.stderr.decode().strip(),
                "needed": names.stdout.decode().splitlines(),
                "untouched": path.read_bytes() == data,
                "source": hashlib.sha256(data).hexdigest(),
            }
assert args.source.read_bytes() == source
print(json.dumps(rows, indent=2))
