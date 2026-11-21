import struct,pathlib,sys,hashlib
def read(file):
 b=pathlib.Path(file).read_bytes()
 if b[:4]!=b'\x7fELF':return 'SENTINEL'
 u=lambda off:struct.unpack_from('<I',b,off)[0]
 ph=[struct.unpack_from('<8I',b,i) for i in range(u(28),u(28)+int.from_bytes(b[44:46],'little')*32,32)]
 rw=next(x for x in ph if x[0]==1 and x[6]==6);d=next(x for x in ph if x[0]==2)
 def byte(va):
  result=None
  for tp,off,addr,_,files,mem,flags,align in ph:
   if tp!=1 or not addr//4096*4096<=va<(addr+mem+4095)//4096*4096:continue
   ix=va-addr+off
   result= b[ix] if flags&4 and ix>=0 and ix<len(b) and (files==mem or va<addr+files) else (0 if flags&4 else None)
  if result is None:raise ValueError(f'unmapped {va:x}')
  return result
 def word(a):return int.from_bytes(bytes(byte(a+i) for i in range(4)),'little')
 def names(a):
  vals=[];pool=None
  while (k:=word(a))!=0:
   v=word(a+4)
   if k==1:vals.append(v)
   if k==5:pool=v
   a+=8
  out=[]
  for i in vals:
   raw=bytearray()
   while (v:=byte(pool+i))!=0:raw.append(v);i+=1
   out.append(raw.decode('ascii'))
  return out
 return [names(d[2]),names(rw[2]),hashlib.sha256(b).hexdigest()]
for f in sys.argv[1:]:print(f,read(f))
