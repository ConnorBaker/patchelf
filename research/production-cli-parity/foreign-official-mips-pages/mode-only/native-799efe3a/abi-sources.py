import struct, argparse
from pathlib import Path
ap=argparse.ArgumentParser();ap.add_argument('out',type=Path);a=ap.parse_args();a.out.mkdir(exist_ok=False)
names=b'\0.shstrtab\0.dynsym\0.dynstr\0'
for size,idx in [(0,0),(1,0),(1,1),(2,1)]:
 d=bytearray(512)
 d[:16]=bytes.fromhex('7f454c46020101000000000000000000')
 struct.pack_into('<HHIQQQIHHHHHH',d,16,1,183,1,0,0,256,0,64,56,0,64,4,1)
 d[64:64+len(names)]=names
 struct.pack_into('<IBBHQQ',d,120,idx,0,0,0,0,0)
 def section(i,n,t,off,length,link,info,align,ent):
  struct.pack_into('<IIQQQQIIQQ',d,256+64*i,names.index(n),t,0,0,off,length,link,info,align,ent)
 section(1,b'.shstrtab',3,64,len(names),0,0,1,0)
 section(2,b'.dynsym',11,96,48,3,2,8,24)
 section(3,b'.dynstr',3,160,size,0,0,1,0)
 (a.out/f'{size}-{idx}.o').write_bytes(d)

b=bytearray((a.out/'2-1.o').read_bytes());b[160]=90;(a.out/'nonzero-first.o').write_bytes(b)
b=bytearray((a.out/'2-1.o').read_bytes());b[161]=120;(a.out/'unterminated.o').write_bytes(b)
b=bytearray((a.out/'0-0.o').read_bytes());b[64]=90;(a.out/'nonzero-shstr-first.o').write_bytes(b)
