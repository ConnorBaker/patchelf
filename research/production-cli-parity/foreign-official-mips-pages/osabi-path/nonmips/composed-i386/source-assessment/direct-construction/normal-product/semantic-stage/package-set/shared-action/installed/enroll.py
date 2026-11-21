import struct
from pathlib import Path
def make(source,d):
 src=source.read_bytes();ph=struct.unpack_from('<I',src,28)[0]
 width,count=struct.unpack_from('<HH',src,42)
 p,=[ph+width*i for i in range(count) if struct.unpack_from('<I',src,ph+width*i)[0]==2]
 off,size=struct.unpack_from('<I',src,p+4)[0],struct.unpack_from('<I',src,p+16)[0]
 i=next(i for i in range(off,off+size,8) if struct.unpack_from('<I',src,i)[0]==0)
 assert i+16<=off+size and src[i:i+16]==bytes(16)
 for label,tag in [('auxiliary',0x7ffffffd),('depaudit',0x6ffffefb)]:
  for name,index in [('original',16),('changed',41)]:
   b=bytearray(src);struct.pack_into('<II',b,i,tag,index);(d/(label+'-'+name)).write_bytes(b)
if __name__=='__main__':make(Path('../source.elf'),Path('.'))
