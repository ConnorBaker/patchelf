"""Keep the exported object's virtual address by moving the dynamic table within its original LOAD page."""
import hashlib, struct, sys
from pathlib import Path
source, low, target = map(Path,sys.argv[1:])
src=source.read_bytes(); b=bytearray(low.read_bytes())
get=lambda data,fmt,off:struct.unpack_from('<'+fmt,data,off)
put=lambda fmt,o,*values:struct.pack_into('<'+fmt,b,o,*values)
shoff=get(b,'Q',40)[0]; count=get(b,'H',60)[0]
sections=[get(b,'II4QII2Q',shoff+64*i) for i in range(count)]
dyn=next(s for s in sections if s[1]==6)
offset=0xfc00; address=dyn[3]+offset-dyn[4]
assert all(x==0 for x in b[offset:offset+dyn[5]]) and offset+dyn[5]<=dyn[4]
b[offset:offset+dyn[5]]=b[dyn[4]:dyn[4]+dyn[5]]
b[dyn[4]:dyn[4]+dyn[5]]=src[dyn[4]:dyn[4]+dyn[5]]
for i in range(get(b,'H',56)[0]):
 pos=get(b,'Q',32)[0]+56*i
 kind,flags,off,va,pa,fs,ms,align=get(b,'II6Q',pos)
 if kind==2:put('QQQ',pos+8,offset,address,address)
 if kind in (1,0x6474e552) and off==dyn[4]:
  delta=off-offset;put('QQQQQ',pos+8,offset,va-delta,pa-delta,fs+delta,ms+delta)
put('QQ',shoff+64*sections.index(dyn)+16,address,offset)
for s in sections:
 if s[1] not in (2,11):continue
 st=sections[s[6]];names=b[st[4]:st[4]+st[5]]
 for pos in range(s[4],s[4]+s[5],24):
  n=get(b,'I',pos)[0];name=names[n:names.index(0,n)]
  if name==b'second_need':put('H',pos+6,count)
  if name==b'_GLOBAL_OFFSET_TABLE_':
   got_addr=get(src,'Q',pos+8)[0]
   got=next(h for h in sections if h[3]==got_addr and h[5]==8)
   assert get(src,'Q',got[4])[0]==dyn[3]
   put('Q',got[4],address)
  if name==b'_DYNAMIC' or (b[pos+4]%16==3 and get(b,'H',pos+6)[0]==sections.index(dyn)):
   put('Q',pos+8,address)
assert len(b)==shoff+64*count
put('H',60,count+1)
b.extend(struct.pack('<II4QII2Q',0,1,3,dyn[3]+16,dyn[4]+16,1,0,0,1,0))
target.write_bytes(b)
print(hashlib.sha256(b).hexdigest())
