import gzip,json,os,sys,subprocess
from pathlib import Path
from graphlib import TopologicalSorter
w=Path(sys.argv[1]).resolve();sdk=Path(sys.argv[2]).resolve()
g=json.load(gzip.open(sys.argv[3]));roots={'Patchelf.Main'}
q=list(roots);seen=set()
while q:
 k=q.pop()
 if k not in seen:seen.add(k);q.extend(g[k]['direct'])
changes={'Patchelf.Elf.ShrinkPath','Patchelf.CLI.PathOccurrences','Patchelf.CLI.PathRows','Patchelf.CLI.Flags'}
done=set();env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
for n in TopologicalSorter({k:list(g[k]['direct']) for k in seen}).static_order():
 if n not in changes and not done.intersection(g[n]['direct']):continue
 f=Path(*n.split('.'));stem=w/f
 for ext in ('.olean','.ir','.olean.private','.olean.server'):stem.with_suffix(ext).unlink(missing_ok=True)
 subprocess.run([sdk/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f.with_suffix('.lean')],cwd=w,env=env,check=True)
 done.add(n);print(n,flush=True)
print(len(done),flush=True)
