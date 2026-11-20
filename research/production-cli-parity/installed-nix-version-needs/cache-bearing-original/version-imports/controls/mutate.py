"""Change only VERSYM[1] on the recorded ELF64 little-endian cache-free CLI."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("output", type=Path)
parser.add_argument("field", choices=("ordinal", "hidden"), default="ordinal", nargs="?")
args = parser.parse_args()
source, output = args.source, args.output
original = source.read_bytes()
data = bytearray(original)
assert original[:6] == b"\x7fELF\x02\x01"
phoff, = struct.unpack_from("<Q", data, 32)
stride, count = struct.unpack_from("<HH", data, 54)
programs = [struct.unpack_from("<II6Q", data, phoff + i * stride) for i in range(count)]
dynamic, = [p for p in programs if p[0] == 2]
entries = []
for position in range(dynamic[2], dynamic[2] + dynamic[5], 16):
    tag, value = struct.unpack_from("<QQ", data, position)
    if tag == 0:
        break
    entries.append((tag, value))
base, = [v for tag, v in entries if tag == 0x6ffffff0]
address = base + 2
offset, = [p[2] + address - p[3] for p in programs
           if p[0] == 1 and p[3] <= address and address + 2 <= p[3] + p[5]]
assert struct.unpack_from("<H", data, offset)[0] == 2
value = 3 if args.field == "ordinal" else 0x8002
struct.pack_into("<H", data, offset, value)
output.write_bytes(data)
print(json.dumps({"input": hashlib.sha256(original).hexdigest(),
                  "result": hashlib.sha256(data).hexdigest(),
                  "symbol": 1, "root": base, "fileOffset": offset,
                  "prior": 2, "new": value}, indent=2))
