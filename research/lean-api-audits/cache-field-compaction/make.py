import struct,sys
from pathlib import Path
d=Path(sys.argv[1]);data=bytearray(Path(sys.argv[2]).read_bytes())
p,=struct.unpack_from('<Q',data,40);n,=struct.unpack_from('<H',data,60);assert n==41
start=(len(data)+7)&~7;data.extend(b'\0'*(start-len(data)))
rows=data[p:p+n*64];data.extend(rows)
# user section's one-byte application payload watches the overlapping destination.
pos=start+n*64+44
def row(flag,off,sz,info):
 return struct.pack('<IIQQQQIIQQ',0,0x80000042,flag,0,off,sz,0,info,1,0)
for name,original in [('equal',38),('conflict',37)]:
 b=data+row(0,pos,1,original)+row(0x40,0,0,39)
 struct.pack_into('<Q',b,40,start);struct.pack_into('<H',b,60,n+2)
 (d/(name+'.src')).write_bytes(b)
