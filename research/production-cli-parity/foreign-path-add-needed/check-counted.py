import struct,sys
from pathlib import Path
for arg in sys.argv[1:]:
 b=Path(arg).read_bytes()
 if len(b)<64:continue
 fmt='<' if b[5]==1 else '>'
 wide=b[4]==2; w=8 if wide else 4
 def word(i):return int.from_bytes(b[i:i+w],'little' if fmt=='<' else 'big')
 base=word(32 if wide else 28);step,n=struct.unpack_from(fmt+'HH',b,54 if wide else 42)
 hs=[]
 for i in range(n):
  j=base+i*step;hs.append((struct.unpack_from(fmt+'I',b,j)[0],word(j+(8 if wide else 4)),word(j+(16 if wide else 8)),word(j+(32 if wide else 16))))
 _,off,_,lim=next(x for x in hs if x[0]==2);rs=[]
 for x in range(off,off+lim,w*2):
  t=word(x)
  if not t:break
  rs.append((t,word(x+w)))
 va=next(v for t,v in rs if t==5);_,o,x,_=next(h for h in hs if h[0]==1 and h[2]<=va<h[2]+h[3])
 idx=next(v for t,v in rs if t==1);print(arg,idx,b[o+va-x+idx:o+va-x+idx+25])
