"""Move one PLT RELA window onto the unchanged high byte of the inserted path index."""
from pathlib import Path
import struct,sys
data=bytearray(Path(sys.argv[1]).read_bytes())
phoff,=struct.unpack_from('<Q',data,32);step,count=struct.unpack_from('<HH',data,54)
rows=[struct.unpack_from('<II6Q',data,phoff+j*step) for j in range(count)]
dyn,=[p for p in rows if p[0]==2]
tags={}
for pos in range(dyn[2],dyn[2]+dyn[5],16):
    tag,val=struct.unpack_from('<QQ',data,pos)
    if not tag: break
    tags[tag]=pos+8
addr=dyn[3]+pos-dyn[2]+15
struct.pack_into('<Q',data,tags[23],addr);struct.pack_into('<Q',data,tags[2],24)
assert pos==65040 and addr==130591
Path(sys.argv[2]).write_bytes(data)
