from pathlib import Path
from itertools import product
import string,struct,sys
src,out=map(Path,sys.argv[1:]);b=bytearray(src.read_bytes())
w=lambda off,v:struct.pack_into('<I',b,off,v)
h=lambda off,v:struct.pack_into('<H',b,off,v)
def gnu_hash(s):
 v=5381
 for c in s:v=(33*v+c)&0xffffffff
 return v
def name(target):
 for lead in product(b'abcdefghijklmnopqrstuvwxyz',repeat=4):
  m=(target-gnu_hash(lead)*33**4-65*sum(33**k for k in range(4)))&0xffffffff
  if m<33**4:
   return bytes(lead)+bytes(65+(m//33**j%33) for j in (3,2,1,0))
 raise ValueError('no preimage')
q=name(14);assert gnu_hash(q)==14;print(q)
w(0x2f94,0x2ed0);w(0x2fa4,0x300);w(0x2fcc,0x900)
w(52+16,0xa00);w(52+20,0xa00)
pool=b[0x19c:0x19c+34]+q+b'\0';b[0x800:0x800+len(pool)]=pool
w(0x2f9c,0x800);w(0x2fac,len(pool))
sh=struct.unpack_from('<I',b,32)[0]
for i in range(struct.unpack_from('<H',b,48)[0]):
 r=sh+i*40
 if struct.unpack_from('<II',b,r+12)==(0x19c,0x19c):w(r+12,0x800);w(r+16,0x800);w(r+20,len(pool))
b[0x300:0x300+16*50]=bytes(16*50);b[0x900:0x900+100]=bytes(100)
b[0x300+40*16:0x300+41*16]=b[0x14c+3*16:0x14c+4*16];w(0x300+40*16,34);h(0x900+40*2,14)
w(0xf8,50)
for j,val in enumerate((1,1,1,5,0x4001,40)):w(0x2ed0+4*j,val)
assert 0x2ed0+24+(40-1)*4==0x2f84
out.write_bytes(b)
