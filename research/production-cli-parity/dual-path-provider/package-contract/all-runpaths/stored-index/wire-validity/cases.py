import sys,json,subprocess as sp,os,hashlib,struct
from pathlib import Path
sdk,upper,lower,d,fixture=map(Path,sys.argv[1:]);sys.dont_write_bytecode=True;sys.path.insert(0,str(fixture));from fixture import sections
env=os.environ|{'LEAN_PATH':str(upper)+':'+str(lower),'LC_ALL':'C'}
def lean(mod,*args):return sp.check_output([sdk/'lean','--run',upper/(mod+'.lean'),*args],env=env,cwd=d,text=True).strip()
def load(p):return sp.check_output([sys.executable,'-c','import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).value())',d/p],cwd=d,env=env|{'LD_LIBRARY_PATH':str(d)},text=True).strip()
rec={}
for n in ['27','28','29','30','absent']:
 out=n+'.out'; lean('Apply',n,'RIGIN',out);src=(d/n).read_bytes();dst=(d/out).read_bytes();tabs=sections(src)
 a,b=[str(tabs[s][2][6]) for s in ('.dynamic','.dynsym')]
 ob=lean('Probe',a,b,n,out);print(ob,flush=True)
 checks=[load(n),load(out)];assert checks==['37','37'];off=tabs['.dynamic'][2][4]
 diffs=[(i,x,y) for i,(x,y) in enumerate(zip(src,dst)) if x!=y];assert len(diffs)==2 and sorted((x,y) for _,x,y in diffs)==[(27,29),(29,15)]
 assert all('linked=Except.ok ()' in s for s in ob.splitlines())
 assert ('default=Except.ok ()' in ob.splitlines()[1])==(n in ('30','absent'))
 assert ('default=Except.ok ()' in ob.splitlines()[0])==(n!='27')
 rec[n]=dict(defaultAndLinked=ob,source=hashlib.sha256(src).hexdigest(),output=hashlib.sha256(dst).hexdigest(),changes=diffs,loads=checks)
(d/'cases.json').write_text(json.dumps(rec,indent=2)+'\n')
