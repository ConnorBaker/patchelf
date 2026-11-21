import gzip,json,sys,subprocess,os,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
w=Path.cwd()/'new';src=Path.cwd()/'base'
g=json.load(gzip.open('bindings.json.gz'))
todo=set()
for n in g:
 p=Path(*n.split('.')).with_suffix('.lean')
 if (src/p).read_bytes()!=(w/p).read_bytes():todo.add(n)
while True:
 s=todo|{k for k,v in g.items() if todo.intersection(v['direct'])}
 if s==todo:break
 todo=s
print(len(todo),'reverse',flush=True)
Path('reverse.json').write_text(json.dumps(sorted(todo)))
env=dict(os.environ,LEAN_PATH=str(w));sdk=Path(os.environ['SDK_BIN']).resolve()
def build(n):
 p=Path(*n.split('.'));f=w/p
 for e in ['.olean','.olean.private','.olean.server','.ir']:
  f.with_suffix(e).unlink(missing_ok=True)
 with open(w/(n+'.log'),'w') as log:
  r=subprocess.run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean'),p.with_suffix('.lean')],stdout=log,stderr=subprocess.STDOUT,cwd=w,env=env)
 if r.returncode: raise RuntimeError(n+' '+(w/(n+'.log')).read_text()[:1000])
 if set(g[n]['facets'])-set(e for e in g[n]['facets'] if f.with_suffix(e).is_file()):raise RuntimeError('missing facets '+n)
if '--resume' in sys.argv:
 todo={n for n in todo if not ((w/(n+'.log')).exists() and (w/(n+'.log')).read_text()=='' and (w/Path(*n.split('.')).with_suffix('.olean')).is_file())}
with ThreadPoolExecutor(5) as pool:
 while todo:
  ready=[k for k in sorted(todo) if not todo.intersection(g[k]['direct'])]
  list(pool.map(build,ready));todo.difference_update(ready)
  print('remaining',len(todo),flush=True)
