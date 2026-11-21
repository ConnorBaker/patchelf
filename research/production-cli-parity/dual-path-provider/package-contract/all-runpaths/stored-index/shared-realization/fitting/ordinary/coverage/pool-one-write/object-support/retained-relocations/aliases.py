"""Place libz's nominal PLT RELA reader over DYNAMIC, including one edited field."""
from pathlib import Path
import struct
import sys

source, out = Path(sys.argv[1]), Path(sys.argv[2])
data = source.read_bytes()
u16 = lambda p: struct.unpack_from('<H', data, p)[0]
u64 = lambda p: struct.unpack_from('<Q', data, p)[0]
program = range(u64(32), u64(32)+u16(54)*u16(56), u16(54))
dyn, = [p for p in program if struct.unpack_from('<I', data, p)[0] == 2]
start, va, size = u64(dyn+8), u64(dyn+16), u64(dyn+32)
rows = {}
for p in range(start, start+size, 16):
    if u64(p) == 0:
        break
    rows.setdefault(u64(p), []).append(p)
for name, tag in [('strtab-alias',5),('init-alias',12)]:
    result = bytearray(data)
    anchor, = rows[tag]
    jmprel, = rows[23]
    struct.pack_into('<Q', result, jmprel+8, va+anchor+8-start)
    (out/name).write_bytes(result)
# Isolated comparison of the relocation observer's address and initial-site equations.
old_address = u64(rows[23][0]+8)
wire = data[old_address:old_address+u64(rows[2][0]+8)]  # identity-mapped LOAD on this fixture
for name, location in [('new-table-aligned', 0x16000), ('new-table-unaligned', 0x16001)]:
    result = bytearray(data)
    result[location:location+len(wire)] = wire
    struct.pack_into('<Q', result, rows[23][0]+8, location)
    (out/name).write_bytes(result)
site_va = u64(old_address)
site_offset = site_va-0x10000  # second LOAD in the libz fixture
site = bytearray(data)
site[site_offset] ^= 1
(out/'initial-site').write_bytes(site)
