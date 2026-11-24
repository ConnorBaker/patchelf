from pathlib import Path
from struct import unpack_from
import sys
d=Path(sys.argv[1]);tested={}
def rows(p):
 b=p.read_bytes();at=unpack_from('<Q',b,32)[0];n=unpack_from('<H',b,56)[0]
 return [r for i in range(n) if (r:=unpack_from('<II6Q',b,at+56*i))[0]==1 and r[6]>0]
def recipe(r,q,i):
 # The winning entry has affine file origin up to the start of its BSS.
 fl,fo,va,sz,ms=r[1],r[2],r[3],r[5],r[6]; stop=q if sz==ms else max(0,min(q,va+sz-i*q))
 return fl,stop,(fo//q+i-va//q)*q if stop else None
for name,old,new in [('gzip','gzip-test/old','gzip-test/issued'),('bzip2','bzip2-test/old','bzip2-test/issued'),('GNU equal','coherent.so','coherent.effective'),('GNU disjoint','coherent.so','coherent.disjoint')]:
 a,b=rows(d/old),rows(d/new); counts={}
 for q in [4096,8192,16384,32768,65536]:
  if any(r[2]%q!=r[3]%q for r in a):continue
  def mapping(rs):
   return {i:recipe(r,q,i) for r in rs for i in range(r[3]//q,(r[3]+r[6]+q-1)//q)}
  before,after=mapping(a),mapping(b)
  assert all(v==after[i] for i,v in before.items())
  counts[q]=(len(before),len(after)-len(before))
 tested[name]=counts
print(tested)
