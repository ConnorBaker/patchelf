"""Recompile only source-reverse imports. Re-enumerate compiler-selected files on every edge."""
from pathlib import Path
import gzip,hashlib,json,graphlib,os,sys,subprocess
d=Path(sys.argv[1]).resolve();w=d/'joint';sdk=Path(sys.argv[2]).resolve();env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
old=json.load(gzip.open(d/'selected.json.gz'));new={};changed=set()
sig=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def run(*cmd):
 return subprocess.check_output(cmd,cwd=w,env=env,text=True)
for n in graphlib.TopologicalSorter({n:r['imports'] for n,r in old.items()}).static_order():
 r=old[n];p=Path(*n.split('.'));src=p.with_suffix('.lean')
 seed=n in ('Patchelf.Elf.GrowEOF','Patchelf.Elf.LayoutEngine')
 if seed:
  (w/src).unlink();(w/src).write_bytes((d/'work'/src).read_bytes())
 if seed or changed.intersection(r['imports']):
  changed.add(n)
  for ex in ['.olean',*r['facets']]: (w/p.with_suffix(ex)).unlink()
  print('compile',n,flush=True)
  run(sdk/'lean','-s','131072','-DwarningAsError=true','-o',p.with_suffix('.olean'),src)
 deps={}
 for f in map(Path,run(sdk/'lean','--deps',src).splitlines()):
  if f.is_relative_to(w):deps['.'.join(f.relative_to(w).with_suffix('').parts)]=sig(f)
 assert deps=={k:new[k]['artifact'] for k in r['imports']},n
 body=(w/src).read_text().splitlines()
 new[n]=dict(source=sig(w/src),artifact=sig(w/p.with_suffix('.olean')),facets={ex:sig(w/p.with_suffix(ex)) for ex in r['facets']},direct=deps,physical=len(body),nonblank=sum(bool(line.strip()) for line in body))
 assert seed or new[n]['source']==r['source'],n
with (d/'bindings.json.gz').open('wb') as file:file.write(gzip.compress(json.dumps(new,sort_keys=True).encode(),mtime=0))
print('changed',len(changed),'bound',len(new),sum(len(r['direct']) for r in new.values()),flush=True)
