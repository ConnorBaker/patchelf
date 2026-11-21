from pathlib import Path
import struct,sys
source,dst=map(Path,sys.argv[1:]);b=bytearray(source.read_bytes())
u=lambda pos:struct.unpack_from('<I',b,pos)[0]
sh=u(32);n=struct.unpack_from('<H',b,48)[0];dyn=next(sh+i*40 for i in range(n) if u(sh+i*40+4)==6)
old,size=u(dyn+16),u(dyn+20);new=(len(b)+7)//8*8
b.extend(bytes(new-len(b))+b[old:old+size])
assert (u(old+8),u(old+16))==(1,15)
b[new+8:new+24]=b[new+16:new+24]+b[new+8:new+16]
struct.pack_into('<I',b,dyn+16,new)
dst.write_bytes(b)
