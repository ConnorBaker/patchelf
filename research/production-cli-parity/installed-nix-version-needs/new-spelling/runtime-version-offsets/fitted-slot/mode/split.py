from pathlib import Path
import struct,sys
a,out=map(Path,sys.argv[1:])
b=bytearray(a.read_bytes())
un=lambda fmt,o:struct.unpack_from('<'+fmt,b,o)
put=lambda fmt,o,*x:struct.pack_into('<'+fmt,b,o,*x)
sh=[(un('Q',40)[0]+64*i,un('II4QII2Q',un('Q',40)[0]+64*i)) for i in range(un('H',60)[0])]
i,dyn=next((i,s) for i,s in sh if s[1]==6);off=0xfc00
b[off:off+dyn[5]]=b[dyn[4]:dyn[4]+dyn[5]]
put('QQ',i+16,dyn[3]+off-dyn[4],off)
for i in range(un('H',56)[0]):
 j=un('Q',32)[0]+56*i;tag,flags,pos,va,pa,sz,ms,align=un('II6Q',j)
 if tag==1 and pos==dyn[4]:
  delta=pos-off
  put('QQQQQ',j+8,off,va-delta,pa-delta,sz+delta,ms+delta)
out.write_bytes(b)
