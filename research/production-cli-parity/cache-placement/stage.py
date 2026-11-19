from pathlib import Path
import struct
p=Path('..')
lean=(p/'cache-final').read_bytes()
source=(p/'path-final').read_bytes()
c=(p/'cache-C').read_bytes()
def hdr(b): return struct.unpack_from('<HHIQQQIHHHHHH',b,16)
def rows(b):
 h=hdr(b)
 return [(h[4]+i*h[8],struct.unpack_from('<IIQQQQQQ',b,h[4]+i*h[8])) for i in range(h[9])]
def cache(b):return next(r for _,r in rows(b) if r[0]==1 and r[3]==0x1030000)
old=cache(lean)[2];compact=cache(c)[2]
assert old>compact>=len(source) and not any(lean[len(source):old])
delta=old-compact
def shifted(off):return off-delta if off>=old else off
out=bytearray(lean[:compact]+lean[old:])
h=hdr(lean)
for k in [32,40]:struct.pack_into('<Q',out,k,shifted(struct.unpack_from('<Q',lean,k)[0]))
for at,row in rows(lean):struct.pack_into('<Q',out,shifted(at)+8,shifted(row[2]))
for i in range(h[11]):
 at=h[5]+i*h[10]
 struct.pack_into('<Q',out,shifted(at)+24,shifted(struct.unpack_from('<Q',lean,at+24)[0]))
Path('staged').write_bytes(out)
