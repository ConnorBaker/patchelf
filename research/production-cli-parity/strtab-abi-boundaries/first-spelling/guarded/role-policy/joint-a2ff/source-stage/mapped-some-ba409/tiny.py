import struct
from pathlib import Path
b=bytearray(64+2*56)
def alloc(body,align):
    b.extend(bytes(-len(b)%align))
    start=len(b); b.extend(body); return start,len(body)
names=b'\0.text\0.dynstr\0.dynsym\0.hash\0.dynamic\0.shstrtab\0'
pool=b'\0probe\0/old\0/new\0'
tx=alloc(bytes.fromhex('20098052c0035fd6'),4)
ds=alloc(pool,1)
sy=alloc(bytes(24)+struct.pack('<IBBHQQ',1,0x12,0,1,tx[0],8),8)
ha=alloc(struct.pack('<IIIII',1,2,1,0,0),4)
rows=[(4,ha[0]),(5,ds[0]),(6,sy[0]),(10,ds[1]),(11,24),(29,7),(0,0),(0,0)]
dy=alloc(b''.join(struct.pack('<QQ',*row) for row in rows),8)
sh=alloc(names,1)
sections=[bytes(64)]
for name,k,flags,at,link,info,al,en in [(b'.text',1,6,tx,0,0,4,0),(b'.dynstr',3,2,ds,0,0,1,0),(b'.dynsym',11,2,sy,2,1,8,24),(b'.hash',5,2,ha,3,0,4,4),(b'.dynamic',6,3,dy,2,0,8,16),(b'.shstrtab',3,0,sh,0,0,1,0)]:
    off,sz=at
    sections.append(struct.pack('<IIQQQQIIQQ',names.index(name),k,flags,off if flags else 0,off,sz,link,info,al,en))
sht=alloc(b''.join(sections),8)
b[:64]=struct.pack('<16sHHIQQQIHHHHHH',b'\x7fELF\2\1\1'+bytes(9),3,183,1,0,64,sht[0],0,64,56,2,64,7,6)
for i,p in enumerate([(1,7,0,0,0,len(b),len(b),4096),(2,6,dy[0],dy[0],dy[0],dy[1],dy[1],8)]):
    b[64+i*56:120+i*56]=struct.pack('<IIQQQQQQ',*p)
Path('tiny.so').write_bytes(b)
