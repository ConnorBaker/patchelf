import struct as st,hashlib
from pathlib import Path
h=lambda b:hashlib.sha256(b).hexdigest()
def geom(b):
 shoff,=st.unpack_from('<Q',b,40);po,=st.unpack_from('<Q',b,32);phsize,pn,ss,sn=st.unpack_from('<HHHH',b,54)
 sh=[st.unpack_from('<IIQQQQIIQQ',b,shoff+i*ss) for i in range(sn)]
 ph=[st.unpack_from('<IIQQQQQQ',b,po+i*phsize) for i in range(pn)]
 def dyn(buf):
  rows=[]
  for idx in range(0,len(buf)-15,16):
   t,v=st.unpack_from('<QQ',buf,idx)
   if not t:return rows,{'bytes':len(buf)-idx-16,'nonzero':sum(x!=0 for x in buf[idx+16:])}
   rows.append((t,v))
  raise ValueError('unterminated')
 def fetch(v,n):
  a=[p for p in ph if p[0]==1 and p[3]<=v and v+n<=p[3]+p[5]];p,=a
  o=p[2]+v-p[3];return b[o:o+n]
 tags={1,14,15,29,0x6ffffefa,0x6ffffefb,0x7ffffffd,0x7fffffff,0x6ffffefc}
 def names(rows,pool):return [[t,pool[n:pool.index(0,n)].decode('ascii','backslashreplace')] for t,n in rows if t in tags]
 sec=[]
 for s in sh:
  if s[1]!=6:continue
  rows,tail=dyn(b[s[4]:s[4]+s[5]]);p=sh[s[6]];sec.append((names(rows,b[p[4]:p[4]+p[5]]),tail))
 pt=[]
 for p in ph:
  if p[0]!=2:continue
  rows,tail=dyn(fetch(p[3],p[5]));m=dict(rows);pt.append((names(rows,fetch(m[5],m[10])),tail))
 return dict(section=sec,mapped=pt,loads=[[p[3]+p[5],p[6]-p[5]] for p in ph if p[0]==1 and p[6]>p[5]])
