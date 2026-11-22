"""Change just the SONAME row to a backed version-symbol pointer."""
import struct
import sys
from pathlib import Path
src, dst = map(Path,sys.argv[1:])
b=bytearray(src.read_bytes())
phoff=struct.unpack_from('<Q',b,32)[0]
step,count=struct.unpack_from('<HH',b,54)
dynamic=next(struct.unpack_from('<Q',b,i+8)[0] for i in range(phoff,phoff+step*count,step)
             if struct.unpack_from('<I',b,i)[0]==2)
rows={}
for off in range(dynamic,len(b),16):
    tag,value=struct.unpack_from('<QQ',b,off)
    if not tag: break
    rows[tag]=(off,value)
struct.pack_into('<QQ',b,rows[14][0],0x6ffffff0,rows[6][1])
dst.write_bytes(b)
