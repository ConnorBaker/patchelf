from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os,sys,json,gzip,hashlib,subprocess,graphlib
d=Path(sys.argv[1]);g=json.load(gzip.open(d/'base.gz'));w=d/'new';sdk=Path(os.environ['PROOF_SDK']);env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
selected=set(json.loads((d/'affected.json').read_text()))
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def comp(k):
 st=Path(k.replace('.','/'));f=w/st.with_suffix('.lean')
 for ext in ['.ir','.olean','.olean.private','.olean.server']:(w/st).with_suffix(ext).unlink(missing_ok=True)
 r=subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',st.with_suffix('.olean'),st.with_suffix('.lean')],cwd=w,env=env,capture_output=True)
 (d/(k+'.log')).write_bytes(r.stdout+r.stderr);r.check_returncode()
order=graphlib.TopologicalSorter({k:set(g[k]['direct'])&selected for k in selected});order.prepare()
with ThreadPoolExecutor(max_workers=4)as pool:
 while order.is_active():
  ks=order.get_ready();list(pool.map(comp,ks));order.done(*ks)
reachable=set()
def visit(k):
 if k in reachable:return
 reachable.add(k)
 for n in g[k]['direct']:visit(n)
visit('Patchelf.Main')
def audit(k):
 st=Path(k.replace('.','/'));f=(w/st).with_suffix('.lean');lines=f.read_text().splitlines()
 deps={'.'.join(p.relative_to(w).with_suffix('').parts):h(p) for l in subprocess.check_output([sdk/'lean','--deps',st.with_suffix('.lean')],env=env,cwd=w,text=True).splitlines() if (p:=Path(l)).is_relative_to(w)}
 assert set(deps)==set(g[k]['direct']),k
 return k,dict(source=h(f),direct=deps,physical=len(lines),nonblank=sum(bool(l.strip())for l in lines),facets={ex:h(f.with_suffix(ex))for ex in ['.olean','.ir','.olean.private','.olean.server']if f.with_suffix(ex).is_file()})
with ThreadPoolExecutor(max_workers=4)as pool:o=dict(pool.map(audit,sorted(reachable)))
assert all(o[n]['facets']['.olean']==v for r in o.values() for n,v in r['direct'].items())
(d/'bound.json.gz').write_bytes(gzip.compress(json.dumps(o,sort_keys=True).encode(),mtime=0))
print('main',len(o),sum(r['physical']for r in o.values()),sum(r['nonblank'] for r in o.values()),sum(len(r['direct'])for r in o.values()))
