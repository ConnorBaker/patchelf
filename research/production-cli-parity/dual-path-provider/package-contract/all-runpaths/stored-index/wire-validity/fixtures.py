"""Use a separate nonallocated string table for the typed name .dynstr."""
from pathlib import Path
import struct,sys
sys.dont_write_bytecode=True
sys.path.insert(0,sys.argv[1]);from fixture import sections
w=Path(sys.argv[2]);base=(w/'control').read_bytes();hs=sections(base)
_,co,c=hs['.comment'];_,ro,rt=hs['.dynstr'];di,_,dy=hs['.dynamic']
rows=[(pos,*struct.unpack_from('<QQ',base,pos)) for pos in range(dy[4],dy[4]+dy[5],16)]
pos,_,old=next(row for row in rows if row[1]==29)
k=old+2; assert base[rt[4]+k:rt[4]+k+6]==b'RIGIN\0'
for length in [k-2,k-1,k,k+1,None]:
 b=bytearray(base)
 struct.pack_into('<I',b,ro,c[0])
 if length is not None:
  struct.pack_into('<II',b,co,rt[0],3)
  struct.pack_into('<Q',b,co+32,length)
  b[c[4]:c[4]+length]=b'\0'+b'Q'*(length-2)+b'\0'
 else: # use a distinct name at the existing .comment, so neither section is named .dynstr
  struct.pack_into('<I',b,co,rt[0]+1)
 case='absent' if length is None else str(length)
 (w/case).write_bytes(b)
print(old,k)
