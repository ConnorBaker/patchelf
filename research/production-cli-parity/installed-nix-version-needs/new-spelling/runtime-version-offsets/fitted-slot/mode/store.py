import sys,struct
from pathlib import Path
p=Path(sys.argv[1]);src=p/'nominal-agrees.so';b=bytearray(src.read_bytes());pool=0xa00;ix=69
name='sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib'
path=b'$ORIGIN/providers:/nix/store/'+name.encode()+b'/lib'
b[pool+ix:pool+ix+len(path)+1]=path+b'\0';newlen=ix+len(path)+1
u=lambda fmt,i:struct.unpack_from('<'+fmt,b,i)
setv=lambda fmt,i,*xs:struct.pack_into('<'+fmt,b,i,*xs)
for idx in range(u('H',60)[0]):
 h=u('Q',40)[0]+64*idx
 if u('Q',h+24)[0]==pool and u('I',h+4)[0]==3:setv('Q',h+32,newlen)
for idx in range(u('H',56)[0]):
 h=u('Q',32)[0]+56*idx
 if u('I',h)[0]==1 and u('Q',h+8)[0]==0:setv('QQ',h+32,pool+newlen,pool+newlen)
for start in [0xfe90,0x20000,0x30000]:
 for off in range(start,start+336,16):
  tag,val=u('QQ',off)
  if not tag:break
  if tag==10:setv('Q',off+8,newlen)
(p/'store.so').write_bytes(b)
