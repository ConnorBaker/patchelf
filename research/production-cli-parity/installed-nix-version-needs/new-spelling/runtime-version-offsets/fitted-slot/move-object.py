"""Keep the exported one-byte value when converting the DYNAMIC tag that held it."""
import sys,struct,hashlib,json,subprocess
from pathlib import Path
src,low,target=map(Path,sys.argv[1:]);before=src.read_bytes();b=bytearray(low.read_bytes())
u=lambda data,fmt,off:struct.unpack_from('<'+fmt,data,off)
ss=[u(b,'II4QII2Q',u(b,'Q',40)[0]+64*i) for i in range(u(b,'H',60)[0])]
d=next(s for s in ss if s[1]==6)
end=next(i for i in range(d[4],d[4]+d[5],16) if u(b,'Q',i)[0]==0)
tail=end+8
assert tail<d[4]+d[5] and b[tail]==0
b[tail]=29
for table in ss:
 if table[1] not in [2,11]: continue
 p=ss[table[6]]; strings=b[p[4]:p[4]+p[5]]
 for pos in range(table[4],table[4]+table[5],24):
  off=u(b,'I',pos)[0]
  if strings[off:strings.index(0,off)]==b'second_need':
   assert b[pos+4]==0x11
   struct.pack_into('<Q',b,pos+8,d[3]+tail-d[4])
target.write_bytes(b)
print(hashlib.sha256(b).hexdigest(),tail,d[3]+tail-d[4])
