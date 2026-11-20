import struct, sys
from pathlib import Path
p=Path(sys.argv[1])
d=bytearray(p.read_bytes()); shoff=struct.unpack_from('<Q',d,40)[0]; n,strings=struct.unpack_from('<HH',d,60)
hs=[bytearray(d[shoff+i*64:shoff+(i+1)*64]) for i in range(n)]
idx=38
assert struct.unpack_from('<I',hs[idx],4)[0]==7
order=list(range(n))
order[2],order[39]=order[39],order[2]
order[4],order[40]=order[40],order[4]
def move(i): return order.index(i) if i<n else i
struct.pack_into('<H',d,62,move(strings))
for i,h in enumerate(hs):
 kind=struct.unpack_from('<I',h,4)[0]; flags=struct.unpack_from('<Q',h,8)[0]
 if kind in (2,11):
  off,size=struct.unpack_from('<QQ',h,24)
  for j in range(off,off+size,24):
   k=struct.unpack_from('<H',d,j+6)[0];struct.pack_into('<H',d,j+6,move(k))
 for j in [40]+([44] if flags&64 else []):
  k=struct.unpack_from('<I',h,j)[0];struct.pack_into('<I',h,j,move(k))
 d[shoff+move(i)*64:shoff+(move(i)+1)*64]=h
Path(sys.argv[2]).write_bytes(d)
