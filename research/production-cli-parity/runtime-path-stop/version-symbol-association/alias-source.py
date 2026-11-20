"""Derive the runtime DYNAMIC/version alias from the archived AArch64 source."""
import hashlib
from pathlib import Path
import struct
import sys

source, output = map(Path, sys.argv[1:])
data = bytearray(source.read_bytes())
if hashlib.sha256(data).hexdigest() != "4fe9c8c8dddbb3b6b9d321d2804f3d000a69395071697d67f65d654077831360":
    raise ValueError("expected recorded-files.tar.gz source.so")

phoff, = struct.unpack_from("<Q", data, 32)
stride, count = struct.unpack_from("<HH", data, 54)
headers = [struct.unpack_from("<II6Q", data, phoff + i * stride) for i in range(count)]
dynamic, = [p for p in headers if p[0] == 2]
rows = {}
for off in range(dynamic[2], dynamic[2] + dynamic[5], 16):
    tag, value = struct.unpack_from("<QQ", data, off)
    if tag == 0:
        break
    rows[tag] = (off, value)
need = rows[0x6ffffffe][1]
load, = [p for p in headers if p[0] == 1 and p[3] <= need and need + 48 <= p[3] + p[5]]
needoff = load[2] + need - load[3]
for i, version in enumerate((15, 4)):
    struct.pack_into("<H", data, needoff + 16 + i * 16 + 6, version)
alias = dynamic[3] + rows[15][0] - dynamic[2] - 4
struct.pack_into("<Q", data, rows[0x6ffffff0][0] + 8, alias)
with output.open("xb") as f:
    f.write(data)
