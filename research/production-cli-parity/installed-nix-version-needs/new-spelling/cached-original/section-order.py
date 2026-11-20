"""Swap the two installed fixture headers and transport their source references."""
import struct
import sys
from pathlib import Path

src, dst = map(Path, sys.argv[1:])
b = bytearray(src.read_bytes())
assert b[:6] == b"\x7fELF\x02\x01" and not dst.exists()
shoff = struct.unpack_from("<Q", b, 40)[0]
size, count, names = struct.unpack_from("<HHH", b, 58)
assert size == 64
headers = [list(struct.unpack_from("<II4QII2Q", b, shoff + size*i)) for i in range(count)]
strings = headers[names]
pool = b[strings[4]:strings[4]+strings[5]]
labels = [pool[h[0]:pool.index(0, h[0])] for h in headers]
a, z = labels.index(b".note.nixos.ldcache"), labels.index(b".dynsym")
assert a < z and not any(h[1] in (17,18) for h in headers)  # No groups or extended symbol indices.
def change(i):
    return z if i == a else a if i == z else i
for h in headers:
    h[6] = change(h[6])
    if h[1] in (4,9) or h[2] & 0x40:
        h[7] = change(h[7])
    if h[1] in (2,11):
        assert h[9] == 24 and h[5] % 24 == 0
        for i in range(h[4]+6, h[4]+h[5], 24):
            idx, = struct.unpack_from("<H", b, i)
            assert idx != 0xffff
            struct.pack_into("<H", b, i, change(idx))
headers[a], headers[z] = headers[z], headers[a]
for i,h in enumerate(headers):
    struct.pack_into("<II4QII2Q", b, shoff + size*i, *h)
struct.pack_into("<H", b, 62, change(names))
dst.write_bytes(b)
dst.chmod(0o755)
