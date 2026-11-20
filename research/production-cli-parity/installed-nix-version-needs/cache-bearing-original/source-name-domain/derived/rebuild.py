"""Compile the source reverse on an already rebuilt, source-bound f213 import library."""
from pathlib import Path
import sys, os, json, hashlib, subprocess, concurrent.futures
d=Path(sys.argv[1]).resolve(); base=Path(sys.argv[2]).resolve(); out=Path(sys.argv[3]).resolve();out.mkdir(exist_ok=True)
sdk=Path(sys.argv[4]).resolve()
g=json.loads((base/'closure.json').read_bytes()); bound=json.loads((base/'exact-built.json').read_bytes())
def hashat(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def file(n):return Path(*n.split('.'))
def source(n):
 p=d/(n+'.lean')
 return p if p.is_file() else base/'src'/file(n).with_suffix('.lean')
def deps(n):
 if n in g and hashat(source(n))==g[n]['sourceSha']:return list(g[n]['direct'])
 return [line.split()[1] for line in source(n).read_text().splitlines() if line.startswith('import ') and (line.split()[1] in g or source(line.split()[1]).is_file())]
roots=['OriginalResourceCase','SymbolRights','CoverSuccess','CoveredCases']; graph={}
def visit(n):
 if n in graph:return
 graph[n]=deps(n)
 for i in graph[n]:visit(i)
for n in roots:visit(n)
def closure(n):return {n}.union(*(closure(i) for i in graph[n])) if graph[n] else {n}
import functools
closure=functools.cache(closure)
def changed(n):return n not in g or hashat(source(n))!=g[n]['sourceSha']
work={n for n in graph if any(changed(i) for i in closure(n))}
def path(n):return ((out if n in work else base/'exact')/file(n)).with_suffix('.olean')
def lines(n):
 s=source(n).read_text().splitlines()
 return len(s),sum(bool(l.strip()) for l in s)
def costs(n):
 c=closure(n)
 return {'modules':len(c),'physical':sum(lines(i)[0] for i in c),'nonblank':sum(lines(i)[1] for i in c)}
for n in set(graph)-work:
 assert hashat(path(n))==bound[n]['facets']['.olean'],n
env=os.environ|dict(LEAN_PATH=str(out)+':'+str(base/'exact'),PATH=str(sdk)+':'+os.environ['PATH'])
def unit(n):
 p=source(n);dest=path(n);dest.parent.mkdir(exist_ok=True,parents=True)
 pre={m:hashat(path(m)) for m in graph[n]}
 with open(out/(n+'.log'),'w')as log:
  subprocess.run([sdk/'lean','-DwarningAsError=true','-o',dest,p.name],cwd=p.parent,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
 return {'source':hashat(p),'olean':hashat(dest),'imports':pre}
done=set(graph)-work; todo=work.copy(); jobs={}; records={}
with concurrent.futures.ThreadPoolExecutor(4) as ex:
 while todo or jobs:
  for n in sorted(todo):
   if len(jobs)>=4:break
   if done.issuperset(graph[n]):jobs[ex.submit(unit,n)]=n;todo.remove(n)
  if not jobs:raise RuntimeError(sorted(todo))
  for f in concurrent.futures.wait(jobs,return_when=concurrent.futures.FIRST_COMPLETED).done:
   n=jobs.pop(f);records[n]=f.result();done.add(n);print(n,flush=True)
for n in ['OriginalResourceCommand','SymbolRights','CoverSuccess']:
 subprocess.run([sdk/'leanchecker',n],cwd=out,env=env,check=True)
(out/'bindings.json').write_text(json.dumps({'fresh':records,'retained':{n:hashat(path(n)) for n in sorted(set(graph)-work)},'costs':{n:costs(n) for n in roots+['OriginalResourceCommand']}},indent=2)+'\n')
