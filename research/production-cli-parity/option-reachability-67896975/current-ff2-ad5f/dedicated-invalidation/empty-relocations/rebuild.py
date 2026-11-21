from pathlib import Path
import gzip,json,sys,os,subprocess,hashlib
from graphlib import TopologicalSorter
root=Path(sys.argv[1]).resolve();sdk=Path(sys.argv[2]).resolve();j=json.load(gzip.open(sys.argv[3]));todo=['Patchelf.Main'];g={}
while todo:
 n=todo.pop()
 if n in g:continue
 g[n]=j[n]['direct'];todo.extend(g[n])
changed=set()
for n in TopologicalSorter(g).static_order():
 if n!='Patchelf.Elf.ClassCacheInvalidation' and not set(g[n])&changed:continue
 p=Path(*n.split('.'))
 for ext in ('.olean','.ir','.olean.private','.olean.server'):(root/p).with_suffix(ext).unlink(missing_ok=True)
 subprocess.run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean'),p.with_suffix('.lean')],cwd=root,env=dict(os.environ,LEAN_PATH=str(root)),check=True)
 print(n,flush=True);changed.add(n)
print('modules',len(g),'old',sum(j[n]['physical'] for n in g),'new',sum(len((root/Path(*n.split('.')).with_suffix('.lean')).read_bytes().splitlines()) for n in g),'edges',sum(map(len,g.values())))
