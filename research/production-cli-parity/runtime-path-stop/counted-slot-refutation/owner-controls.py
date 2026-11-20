"""Vary section ownership independently of numeric equality in the sorted ELF64 p1m0 source."""
from argparse import ArgumentParser
from pathlib import Path
import struct

p = ArgumentParser(description=__doc__)
p.add_argument("source", type=Path)
p.add_argument("out", type=Path)
args = p.parse_args()
args.out.mkdir(exist_ok=False)
src = args.source.read_bytes()
off, = struct.unpack_from("<Q", src, 40)
step, count = struct.unpack_from("<HH", src, 58)
rows = [struct.unpack_from("<II4QII2Q", src, off+i*step) for i in range(count)]
dyn, = [r for r in rows if r[1] == 6]
pool = dyn[6]
tab, = [r for r in rows if r[1] == 2]
addr = rows[pool][3]
assert rows[pool][5] > 8 and addr % 32 == 0 and tab[9] == 24
for name, alignment in [("unaltered-alignment", 1), ("raised-alignment", 32)]:
    data = bytearray(src)
    struct.pack_into("<Q", data, off + pool*step + 48, alignment)
    for idx, shndx in [(9, pool), (12, 0xfff1)]:
        at = tab[4] + 24*idx
        assert data[at+4] == 4
        struct.pack_into("<BBHQQ", data, at+4, 1, 0, shndx, addr+7, 1)
    (args.out / (name+".so")).write_bytes(data)

# Expose the owned byte through the real loaded symbol address.
# Reuse the original GNU hash name and ordinal while making it a data object.
sym, = [r for r in rows if r[1] == 11]
assert sym[6] == pool and sym[9] == 24 and data[sym[4]+24+4] == 18
struct.pack_into("<BBHQQ", data, sym[4]+24+4, 17, 0, pool, addr+7, 1)
(args.out / "data-symbol.so").write_bytes(data)

# Keep the data export at a known relative offset while varying its observed byte.
for relative in (38, 39, 40, 42, 46):
    changed = bytearray(data)
    struct.pack_into("<Q", changed, sym[4]+24+8, addr+relative)
    (args.out / f"data-at-{relative}.so").write_bytes(changed)
