"""Read the actual project imports selected by the compiler and bind each interface."""
from pathlib import Path
import gzip,hashlib,json,subprocess,os,sys
from concurrent.futures import ThreadPoolExecutor
repo,rev,work,out=sys.argv[1:];w=Path(work).resolve();out=Path(out)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(o):return subprocess.check_output(['git','-C',repo,'show',o])
def record(p):
 n='.'.join(p.relative_to(w).with_suffix('').parts)
 source=p.read_bytes()
 assert source==git(rev+':lean/'+str(p.relative_to(w))),n
 cmd=['lean','--deps',str(p.relative_to(w))]
 resolved=subprocess.check_output(cmd,cwd=w,env={**os.environ,'LEAN_PATH':str(w)}).decode().splitlines()
 direct={'.'.join(q.relative_to(w).with_suffix('').parts):sha(q) for x in resolved if (q:=Path(x)).is_relative_to(w)}
 facets={ext:sha(p.with_suffix(ext)) for ext in ['.olean','.ir','.olean.private','.olean.server']}
 return n,dict(source=sha(p),facets=facets,direct=direct,physical=len(source.splitlines()),nonblank=sum(bool(line.strip()) for line in source.splitlines()))
g={}
pending={'Patchelf'}
with ThreadPoolExecutor(4) as pool:
 while pending:
  paths=[w/(n.replace('.','/')+'.lean') for n in sorted(pending)]
  batch=dict(pool.map(record,paths));g.update(batch)
  pending={dep for r in batch.values() for dep in r['direct']} - g.keys()
for n,r in g.items():
 for dep,h in r['direct'].items(): assert h==g[dep]['facets']['.olean'],(n,dep)
closed=set()
def visit(n):
 if n not in closed:
  closed.add(n)
  for dep in g[n]['direct']:visit(dep)
visit('Patchelf');assert closed==set(g)
out.write_bytes(gzip.compress(json.dumps(g,sort_keys=True).encode(),mtime=0))
print(len(g),sum(len(r['direct']) for r in g.values()),sum(r['physical'] for r in g.values()),sum(r['nonblank'] for r in g.values()),len(g)*5)
