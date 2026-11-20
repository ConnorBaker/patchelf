import argparse, concurrent.futures, hashlib,json,struct,subprocess
from pathlib import Path
ap=argparse.ArgumentParser()
for n in ('lean','runner','source','parent','cpp','out'): ap.add_argument('--'+n,type=Path,required=True)
a=ap.parse_args();b=a.source.read_bytes(); ph,sh=struct.unpack_from('<QQ',b,32);ps,pn,ss,sn=struct.unpack_from('<4H',b,54)
dyn=next(ph+i*ps for i in range(pn) if struct.unpack_from('<I',b,ph+i*ps)[0]==2)
sec=next(sh+i*ss for i in range(sn) if struct.unpack_from('<I',b,sh+i*ss+4)[0]==6)
pos,n=struct.unpack_from('<QQ',b,sec+24);ds=sh+struct.unpack_from('<I',b,sec+40)[0]*ss
pool,poolsize=struct.unpack_from('<QQ',b,ds+24)
z=b[pool:pool+poolsize];old=z.index(b'/old\0');other=z.index(b'answer\0')
calls={'candidate':[a.lean,'--run',a.runner.resolve()],'parent':[a.parent],'cpp':[a.cpp]}
def one(case):
 kind,rows,delta=case;buf=bytearray(b);loc=a.out/(kind+'.so')
 struct.pack_into('<I',buf,dyn,0)
 if kind=='debug':struct.pack_into('<I',buf,sec+4,8)
 for i,(t,v) in enumerate(rows):struct.pack_into('<QQ',buf,pos+16*i,t,v)
 length=16*len(rows)+delta
 struct.pack_into('<Q',buf,sec+32,length);loc.write_bytes(buf)
 results={}
 for key,args in calls.items():
  r=subprocess.run([*args,'--print-rpath',loc],capture_output=True)
  results[key]=[r.returncode,r.stdout.decode(),r.stderr.decode()]
 return dict(case=kind,sha=hashlib.sha256(buf).hexdigest(),rows=rows,extent=length,observed=results)
cases=[('post-stop',[(29,old),(0,0),(29,other),(0,0)],0),('duplicate-before',[(29,old),(29,other),(0,0)],0),('post-stop-partial',[(29,old),(0,0),(29,other),(0,0)],1),('mode-preference',[(29,0),(15,old),(0,0)],0),('debug',[(29,old),(0,0)],0)]
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:r=list(ex.map(one,cases))
(a.out/'section-results.json').write_text(json.dumps(r,indent=2)+'\n')
