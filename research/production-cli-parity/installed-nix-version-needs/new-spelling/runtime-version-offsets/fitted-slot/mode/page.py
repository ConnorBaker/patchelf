"""Give nominal PT_DYNAMIC and SHT_DYNAMIC the same address and file offset, with a later page alias."""
import struct,sys
from pathlib import Path
a,out=map(Path,sys.argv[1:]);b=bytearray(a.read_bytes())
q=lambda fmt,o:struct.unpack_from('<'+fmt,b,o)
put=lambda fmt,o,*x:struct.pack_into('<'+fmt,b,o,*x)
sections=[(q('Q',40)[0]+64*i,q('II4QII2Q',q('Q',40)[0]+64*i)) for i in range(q('H',60)[0])]
sht,dyn=next((i,s) for i,s in sections if s[1]==6)
size=dyn[5]; nominal=0x20000; actual=0x30000;addr=0x40000;marker=0x170
body=b[dyn[4]:dyn[4]+size];b.extend(bytes(actual+marker+1-len(b)))
b[nominal:nominal+size]=body;b[actual:actual+size]=body
put('QQ',sht+16,addr,nominal)
for i in range(q('H',56)[0]):
 pos=q('Q',32)[0]+56*i;tag,flags,off,va,pa,fs,ms,align=q('II6Q',pos)
 if tag==2:put('QQQ',pos+8,nominal,addr,addr)
 if tag==0x6474e550:put('II6Q',pos,1,6,nominal,addr,addr,size,size,0x10000)
 if tag==0x6474e551:put('II6Q',pos,1,6,actual+marker,addr+marker,addr+marker,1,1,0x10000)
for _,s in sections:
 if s[1] not in (2,11):continue
 names=sections[s[6]][1];strings=b[names[4]:names[4]+names[5]]
 for pos in range(s[4],s[4]+s[5],24):
  ix=q('I',pos)[0];name=strings[ix:strings.index(0,ix)]
  if name==b'_DYNAMIC' or (b[pos+4]%16==3 and q('Q',pos+8)[0]==dyn[3]):put('Q',pos+8,addr)
  if name==b'_GLOBAL_OFFSET_TABLE_':
   got=next(h for _,h in sections if h[3]==q('Q',pos+8)[0] and h[5]==8)
   assert q('Q',got[4])[0]==dyn[3];put('Q',got[4],addr)
out.write_bytes(b)
