from pathlib import Path
import struct
b=Path('add-needed-anchor.2').read_bytes()
def w(b,i,v):struct.pack_into('<I',b,i,v)
def u(i):return struct.unpack_from('<I',b,i)[0]
ph=[i for i in range(u(28),u(28)+int.from_bytes(b[44:46],'little')*32,32)]
rw=next(i for i in ph if u(i)==1 and u(i+24)==6);off=u(rw+4)
sht=u(32);ns=int.from_bytes(b[48:50],'little');nm=u(sht+int.from_bytes(b[50:52],'little')*40+16)
comm=next(sht+i*40 for i in range(ns) if b[nm+u(sht+i*40):].split(b'\0',1)[0]==b'.comment')
for n,delta in [('blocked',20),('equal',21)]:
 x=bytearray(b);w(x,comm+16,off+delta);w(x,comm+20,1);Path(n).write_bytes(x)
x=bytearray(b);w(x,off,0);Path('empty').write_bytes(x)
x=bytearray(b);w(x,off+4,999999);Path('invalid').write_bytes(x)
x=bytearray(b);indices=[(i,u(i+4)) for i in range(off,off+32*8,8) if u(i)==1]
assert len(indices)>=3
w(x,indices[0][0]+4,indices[2][1]);Path('different').write_bytes(x)
