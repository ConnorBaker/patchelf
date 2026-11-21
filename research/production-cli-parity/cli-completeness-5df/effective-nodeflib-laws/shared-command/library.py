from pathlib import Path
import json,gzip,subprocess,sys,graphlib,os,hashlib,re
from concurrent.futures import ThreadPoolExecutor
d=Path(sys.argv[1]);w=d/'new';a=json.load(gzip.open(d/'bound.json.gz'));n=json.load(gzip.open(d/'native.gz'));sdk=Path(os.environ['PROOF_SDK']);env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
extras=set(n['roots'])-set(a);g={};h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for k in extras:
 p=k.replace('.','/')+'.lean';src=subprocess.check_output(['git','show',(d/'product').read_text()+':lean/'+p]);f=w/p;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(src);g[k]=set(re.findall(r'^(?:public )?(?:meta )?import (?:all )?([A-Za-z0-9_.]+)',src.decode(),re.M))&extras
def one(k):
 p=Path(k.replace('.','/')+'.lean');f=w/p
 r=subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',p.with_suffix('.olean'),p],cwd=w,env=env,capture_output=True)
 (d/(k+'.library.log')).write_bytes(r.stdout+r.stderr);r.check_returncode()
 deps={'.'.join(x.relative_to(w).with_suffix('').parts):h(x) for line in subprocess.check_output([sdk/'lean','--deps',p],cwd=w,env=env,text=True).splitlines() if (x:=Path(line)).is_relative_to(w)}
 lines=f.read_text().splitlines()
 return k,dict(source=h(f),direct=deps,physical=len(lines),nonblank=sum(bool(l.strip()) for l in lines),facets={ext:h(f.with_suffix(ext)) for ext in ['.olean','.ir','.olean.private','.olean.server'] if f.with_suffix(ext).is_file()})
s=graphlib.TopologicalSorter(g);s.prepare()
with ThreadPoolExecutor(max_workers=3) as pool:
 while s.is_active():
  ks=s.get_ready();a.update(pool.map(one,ks));s.done(*ks)
assert all(a[n]['facets']['.olean']==v for r in a.values() for n,v in r['direct'].items())
(d/'complete.json.gz').write_bytes(gzip.compress(json.dumps(a,sort_keys=True).encode(),mtime=0))
print(len(a),sum(r['physical']for r in a.values()),sum(r['nonblank']for r in a.values()),sum(len(r['direct'])for r in a.values()))
