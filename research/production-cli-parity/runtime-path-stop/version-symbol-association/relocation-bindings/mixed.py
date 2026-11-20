"""Move only the runtime VERDEF root into a second read-only mapping of the same bytes."""
import struct
from pathlib import Path
import sys
f=Path(sys.argv[1])
b=bytearray(f.read_bytes())
phoff,=struct.unpack_from('<Q',b,32)
stride,count=struct.unpack_from('<HH',b,54)
row=struct.Struct('<II6Q')
rows=[row.unpack_from(b,phoff+i*stride) for i in range(count)]
spare,=[i for i,p in enumerate(rows) if p[0]==0x6474e551]
first=next(p for p in rows if p[0]==1 and p[2]==0)
dyn=next(p for p in rows if p[0]==2)
pos,=[at for at in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from('<Q',b,at)[0] == 0x6ffffffc]
v,=struct.unpack_from('<Q',b,pos+8)
assert first[3]<=v<first[3]+first[5]
off=first[2]+v-first[3]
# Set one non-base definition to a real imported GLIBC_2.17 slot.
conflict=bytearray(b)
step,=struct.unpack_from('<I',b,off+16)
assert step>=20
struct.pack_into('<H',conflict,off+step+4,16)
Path(sys.argv[2]+'-conflict.so').write_bytes(conflict)
hi=1<<32
row.pack_into(b,phoff+spare*stride,1,4,first[2],hi,hi,first[5],first[5],first[7])
struct.pack_into('<Q',b,pos+8,hi+v-first[3])
Path(sys.argv[2]+'-high.so').write_bytes(b)
