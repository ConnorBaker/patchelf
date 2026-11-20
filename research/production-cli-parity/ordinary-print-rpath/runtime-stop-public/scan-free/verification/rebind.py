"""Recompile the research consumers whose actual compiler inputs changed."""
import argparse,concurrent.futures,functools,gzip,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('sdk','previous','baseline','product','native-receipt','stage'):
 p.add_argument('--'+k,type=lambda x:Path(x).resolve(),required=True)
p.add_argument('--await-leaf',action='append',default=[])
p.add_argument('--reviewed',type=Path)
p.add_argument('--reviewed-lib',type=Path)
p.add_argument('--root',action='append',default=[])
a=p.parse_args();o=a.stage/'olean';src=a.stage/'src';logs=a.stage/'logs'
old=json.loads(gzip.decompress(a.baseline.read_bytes()))['nodes'];proof={m for m,x in old.items() if x['owner']=='research'}
native=json.loads(a.native_receipt.read_bytes());assert native['native']==hashlib.sha256((a.product/'.lake/build/bin/patchelf').read_bytes()).hexdigest()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
sufs=('.olean','.olean.private','.olean.server','.ir')
def facets(l,m):return {s:sha(l/(m+s)) for s in sufs if (l/(m+s)).is_file()}
for l in (src,logs,o):l.mkdir(parents=True,exist_ok=True)
def copy(m,l):
 for s in sufs:
  f=l/(m+s);dest=o/(m+s);dest.parent.mkdir(parents=True,exist_ok=True)
  if f.exists():shutil.copyfile(f,dest)
  else:dest.unlink(missing_ok=True)
for m in proof:
 source=a.previous/'src'/(m+'.lean'); prior=a.previous/'olean'
 assert sha(source)==old[m]['source'] and facets(prior,m)==old[m]['facets'],m
 dest=src/(m+'.lean');dest.parent.mkdir(parents=True,exist_ok=True)
 if not dest.exists():shutil.copyfile(source,dest)
registered=set(proof);proof.update(a.await_leaf)
proof.update(str(f.relative_to(src).with_suffix('')) for f in src.rglob('*.lean'))
# Module-prefix directories let --deps resolve newly added local names before their first build.
# No fabricated .olean is ever on the proof compiler's path.
prefix=a.stage/'discovery'
for m in proof: (prefix/m.split('/')[0]).mkdir(parents=True,exist_ok=True)
prod=a.product/'.lake/build/lib/lean';cli=a.product/'.lake/packages/Cli';clib=cli/'.lake/build/lib/lean'
roots=[o,prod,clib,prefix];env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,roots))}
def deps(f):
 raw=subprocess.check_output([a.sdk/'bin/lean','--deps',f],env=env,text=True).splitlines();ds=[]
 for s in map(Path,raw):
  if s.is_relative_to(a.sdk):continue
  lib=next(l for l in roots if s.is_relative_to(l));ds.append(str(s.relative_to(lib).with_suffix('')))
 return ds
def read(m):
 ow='research' if m in proof else ('Cli' if m=='Cli' or m.startswith('Cli/') else 'production')
 f=(src if ow=='research' else cli if ow=='Cli' else a.product)/(m+'.lean')
 if ow=='research' and not f.is_file() and m in a.await_leaf:
  return dict(owner=ow,source=None,imports=[],facets={})
 if ow!='research':
  lib=prod if ow=='production' else clib
  if ow=='production':assert f.read_bytes()==subprocess.check_output(['git','-C',a.product,'show','HEAD:lean/'+m+'.lean']),m
  copy(m,lib)
 return dict(owner=ow,source=sha(f),imports=deps(f),facets={} if ow=='research' else facets(o,m))
# Empty placeholders for project imports are unnecessary; the real --deps only needs module presence.
for m in registered:
 if not (o/(m+'.olean')).exists():copy(m,a.previous/'olean')
rows={};todo=set(a.root)
while todo:
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
  seq=sorted(todo);rows.update(zip(seq,pool.map(read,seq)))
 todo={d for name in seq for d in rows[name]['imports']}-rows.keys()
@functools.cache
def cone(m):return {m}.union(*(cone(d) for d in rows[m]['imports']))
changed=set()
for m,r in rows.items():
 b=old.get(m,{})
 if any(r[k]!=b.get(k) for k in ('owner','source','imports')) or (r['owner']!='research' and r['facets']!=b.get('facets')):changed.add(m)
waiting={m for m in proof&rows.keys() if cone(m)&changed}; blocked=set()
for m in proof&rows.keys():
 if m not in waiting:
  rows[m]['facets']=facets(a.previous/'olean',m);copy(m,a.previous/'olean')
 else:
  # No other branch can consume an outdated result. Restarts reuse an exact successful input/output stamp.
  if not (logs/(m+'.stamp.json')).exists():(o/(m+'.olean')).unlink(missing_ok=True)
print('CHANGED',sorted(changed),'REVERSE',len(waiting),sorted(waiting),flush=True)
reviewed=json.loads(a.reviewed.read_bytes()) if a.reviewed else {}
def build(m):
 r=rows[m];f=src/(m+'.lean');direct=r['imports'];assert deps(f)==direct
 bindings={d:rows[d]['facets'] for d in sorted(cone(m)-{m})}
 for d,fs in bindings.items():assert fs and fs==facets(o,d), (m,d)
 stamp=logs/(m+'.stamp.json');stamp.parent.mkdir(parents=True,exist_ok=True)
 key=dict(source=r['source'],imports=direct,bindings=bindings)
 if stamp.exists():
  prior=json.loads(stamp.read_bytes())
  if prior['inputs']==key and prior['facets']==facets(o,m):
   r['facets']=prior['facets'];print('BOUND',m,flush=True);return
 candidate=reviewed.get(m)
 if candidate and all(reviewed.get(t,{}).get('source')==rows[t]['source'] and reviewed[t]['imports']==rows[t]['imports'] for t in cone(m)) and all(reviewed[t]['artifact']==d for t,d in bindings.items()) and candidate['artifact']==facets(a.reviewed_lib,m):
  copy(m,a.reviewed_lib);r['facets']=facets(o,m)
  stamp.write_text(json.dumps(dict(inputs=key,facets=r['facets'],source='reviewed-parent'),sort_keys=True)+'\n')
  print('REVIEWED',m,flush=True);return
 out=logs/(m+'.log')
 with out.open('w') as log:
  got=subprocess.run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',o/(m+'.olean'),f],cwd=src,env=os.environ|{'LEAN_PATH':str(o)},stdout=log,stderr=subprocess.STDOUT)
 if got.returncode:raise RuntimeError(out.read_text()[:1000])
 assert sha(f)==r['source'];r['facets']=facets(o,m);stamp.write_text(json.dumps(dict(inputs=key,facets=r['facets']),sort_keys=True)+'\n')
 print('PASS',m,flush=True)
for m in list(waiting):
 if rows[m]['source'] is None:waiting.remove(m);blocked.add(m);print('WAITING FOR SOURCE',m,flush=True)
while waiting:
 ready=sorted(m for m in waiting if not set(rows[m]['imports'])&(waiting|blocked))
 if not ready:break
 with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
  tasks={m:pool.submit(build,m) for m in ready}
  for m,t in tasks.items():
   try:t.result()
   except Exception as exc:print('FAILED',m,str(exc),flush=True);blocked.add(m)
 waiting-=set(ready)
report=dict(nodes=rows,blocked=sorted(blocked),waiting=sorted(waiting),changed=sorted(changed),native=sha(a.native_receipt),baseline=sha(a.baseline))
(a.stage/'rebind.json.gz').write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
raise SystemExit(bool(blocked))
