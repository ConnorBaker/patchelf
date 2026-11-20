import struct,sys
from pathlib import Path
s=bytearray(Path(sys.argv[1]).read_bytes());phoff=struct.unpack_from('<Q',s,32)[0];w,n=struct.unpack_from('<HH',s,54)
rows=[(phoff+i*w,struct.unpack_from('<IIQQQQQQ',s,phoff+i*w)) for i in range(n)]
victim,= [off for off,r in rows if r[0]==0x6474e550]
_,src=next((off,r) for off,r in rows if r[0]==4 and r[2]!=0x20000)
pos,va=src[2],next(r[3]+src[2]-r[2] for _,r in rows if r[0]==1 and r[2]<=src[2]<r[2]+r[5])
assert s[pos+12:pos+16]==b'GNU\0'
s[pos:pos+16]=struct.pack('<III4s',0,4,0x67123456,b'ABCD')
struct.pack_into('<IIQQQQQQ',s,victim,4,4,pos,va,va,16,16,4)
Path(sys.argv[2]).write_bytes(s)
