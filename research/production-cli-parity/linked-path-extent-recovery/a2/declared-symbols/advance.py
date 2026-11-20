"""Move the two elected starts past a leading path row, retaining its physical bytes."""
from pathlib import Path
import sys,struct
src,out=map(Path,sys.argv[1:]);b=bytearray(src.read_bytes());ph,sh=struct.unpack_from('<QQ',b,32)
pht=next(ph+i*56 for i in range(struct.unpack_from('<H',b,56)[0]) if struct.unpack_from('<I',b,ph+i*56)[0]==2)
sht=next(sh+i*64 for i in range(struct.unpack_from('<H',b,60)[0]) if struct.unpack_from('<I',b,sh+i*64+4)[0]==6)
off=struct.unpack_from('<Q',b,sht+24)[0]
assert off==struct.unpack_from('<Q',b,pht+8)[0] and struct.unpack_from('<Q',b,off)[0]==29
for field in [sht+16,sht+24,pht+8,pht+16,pht+24]:
 struct.pack_into('<Q',b,field,struct.unpack_from('<Q',b,field)[0]+16)
for field in [sht+32,pht+32,pht+40]:
 struct.pack_into('<Q',b,field,struct.unpack_from('<Q',b,field)[0]-16)
out.write_bytes(b)
