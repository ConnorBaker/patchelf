from pathlib import Path
from struct import unpack_from as u, pack_into as w
import sys
def parse(b):
 ph,=u('<Q',b,32);p,n=u('<HH',b,54)
 sh,=u('<Q',b,40);s,m,ni=u('<HHH',b,58)
 ss=[u('<IIQQQQIIQQ',b,sh+i*s) for i in range(m)];z=ss[ni];names=b[z[4]:z[4]+z[5]]
 idx={bytes(names[r[0]:].split(b'\0',1)[0]).decode():i for i,r in enumerate(ss)}
 progs=[u('<IIQQQQQQ',b,ph+i*p) for i in range(n)]
 return ph,p,progs,sh,s,ss,idx
def dynamic(b,d):
 out=[]
 for j in range(d[4],d[4]+d[5],16):
  t,v=u('<QQ',b,j)
  if t==0:break
  out.append((t,v))
 return out
src,low,mode,output=map(str,sys.argv[1:])
old=Path(src).read_bytes();lo=Path(low).read_bytes();b=bytearray(old)
ph,p,pr,sh,s,ss,ix=parse(old);_,_,lp,_,_,ls,_=parse(lo);di=ix['.dynamic'];pi=ix['.dynstr'];sy=ss[ix['.symtab']]
dyn,pool,got=ss[di],ls[pi],ss[ix['.got']]
for i,r in enumerate(pr):
 if r[0]==1 and r[1]==5:b[ph+i*p:ph+(i+1)*p]=lo[ph+i*p:ph+(i+1)*p]
b[pool[4]:pool[4]+pool[5]]=lo[pool[4]:pool[4]+pool[5]]
b[sh+pi*s:sh+(pi+1)*s]=lo[sh+pi*s:sh+(pi+1)*s]
for j in range(sy[4],sy[4]+sy[5],sy[9]):
 name,info,other,ndx,v,size=u('<IBBHQQ',b,j)
 if (info&15)==3 and ndx==pi:
  assert u('<Q',lo,j+8)[0]==pool[3]
  b[j+8:j+16]=lo[j+8:j+16]
rows=dynamic(old,dyn);new=dict(dynamic(lo,ls[di]));assert new[29]==ss[pi][5]
rows=[(t,new[t] if t in (5,10) else v) for t,v in rows]
if mode in ('share','split','trailing'):
 end=dyn[4]+dyn[5]; assert u('<Q',b,end)[0]==0,('DT_NULL would overwrite watched GOT',u('<Q',b,end)[0]);assert end+16<=got[4]+got[5] and end==got[4]
 rows=(rows+[(29,new[29])]) if mode=='trailing' else ([(29,new[29])]+rows)
 for j,(t,v) in enumerate(rows):w('<QQ',b,dyn[4]+16*j,t,v)
 i=next(i for i,r in enumerate(pr) if r[0]==2)
 for off in [32,40]:w('<Q',b,ph+i*p+off,dyn[5]+16)
 w('<Q',b,sh+s*di+32,dyn[5]+16)
 if mode=='split':
  for column,value in [(16,got[3]+16),(24,got[4]+16),(32,got[5]-16)]:
   w('<Q',b,sh+s*ix['.got']+column,value)
else:
 dis={'debug':21,'count':0x6ffffff9,'flags':30}[mode]
 assert sum(t==dis for t,v in rows)==1
 rows=[(29,new[29])]+[(t,v) for t,v in rows if t!=dis]
 for j,(t,v) in enumerate(rows):w('<QQ',b,dyn[4]+16*j,t,v)
assert b[got[4]:got[4]+got[5]]==old[got[4]:got[4]+got[5]]
out=Path(output);out.write_bytes(b);out.chmod(0o755)
