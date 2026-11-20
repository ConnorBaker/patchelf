from pathlib import Path
import struct,sys
p,q=map(Path,sys.argv[1:]);b=bytearray(p.read_bytes());u=struct.unpack_from
assert b[:6]==b'\x7fELF\x02\x01'
off=u('<Q',b,32)[0];sz,n=u('<HH',b,54)
dyn,=[u('<IIQQQQQQ',b,off+i*sz) for i in range(n) if u('<I',b,off+i*sz)[0]==2]
ent={}
for pos in range(dyn[2],dyn[2]+dyn[5],16):
 tag,addr=u('<QQ',b,pos)
 if not tag:break
 ent[tag]=(pos,addr)
assert {2,5,23,20}<=ent.keys()
# Select the bytes holding DT_STRTAB (tag and pointer) and its following word.
# The bounded operation rewrites this pointer to the new pool.
for tag,value in [(23,dyn[3]+ent[5][0]-dyn[2]),(2,24)]:struct.pack_into('<Q',b,ent[tag][0]+8,value)
q.write_bytes(b)
