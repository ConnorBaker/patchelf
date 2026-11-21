import hashlib,json,gzip,os,subprocess,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
root=Path(sys.argv[1]).resolve();sdk=Path(sys.argv[2]).resolve();repo=Path(sys.argv[3]).resolve()
product=sys.argv[4]
base=json.load(gzip.open(sys.argv[5]))
env=dict(os.environ,LEAN_PATH=str(root))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def bound(n):
 p=Path(*n.split('.'));f=(root/p).with_suffix('.lean');s=f.read_bytes()
 if n.startswith('Patchelf.') or n=='Patchelf':
  assert s==subprocess.check_output(['git','-C',repo,'show',product+':lean/'+str(p.with_suffix('.lean'))]),n
 deps=subprocess.check_output([sdk/'lean','--deps',p.with_suffix('.lean')],cwd=root,env=env,text=True)
 direct={}
 for line in deps.splitlines():
  q=Path(line)
  if q.is_relative_to(root): direct['.'.join(q.relative_to(root).with_suffix('').parts)]=sha(q)
 assert direct.keys()==base[n]['direct'].keys(),n
 return n,dict(source=sha(f),artifact=sha(f.with_suffix('.olean')),facets={ext:sha(f.with_suffix(ext)) for ext in base[n]['facets']},direct=direct,physical=len(s.splitlines()),nonblank=sum(bool(l.strip()) for l in s.splitlines()))
with ThreadPoolExecutor(5) as pool:g=dict(pool.map(bound,sorted(base)))
for n,v in g.items():
 for k,h in v['direct'].items():assert g[k]['artifact']==h,(n,k)
print(json.dumps(g,sort_keys=True,separators=(',',':')))
