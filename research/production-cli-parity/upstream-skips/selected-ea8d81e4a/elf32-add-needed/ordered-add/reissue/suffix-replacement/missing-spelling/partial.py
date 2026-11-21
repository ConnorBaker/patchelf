"""Rebind the two source-construction results to the actual shipping trial."""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse,gzip,hashlib,json,os,shutil,subprocess as sp,tarfile
arg=argparse.ArgumentParser()
for k in ['parent','candidate','sdk','cases']:arg.add_argument('--'+k,type=Path,required=True)
a=arg.parse_args();p=Path(__file__).resolve().parent
src=a.parent.resolve();w=a.candidate.resolve();sdk=a.sdk.resolve();data=a.cases.resolve()
r=json.load(gzip.open(p/'partial-source.gz'));env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=str(w));sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
with tarfile.open(p/'partial-source.tar.gz')as t:
 local={Path(k).stem for k in t.getnames()};t.extractall(w,filter='data')
diff=set();actual={}
for n in TopologicalSorter({n:z['direct'] for n,z in r.items()}).static_order():
 z=r[n];s=Path(n.replace('.','/'));f=w/s.with_suffix('.lean')
 product=n.startswith(('Patchelf.','Cli.')) and all(Path(str(w/s)+e).is_file() for e in z['facets'])
 if not f.exists():f.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(src/s.with_suffix('.lean'),f)
 if n!='Patchelf.CLI.Flags':assert sha(f)==z['source'],n
 cause=bool(set(z['direct'])&diff)
 if not product:
  if n in local or cause or not all(Path(str(src/s)+e).is_file() for e in z['facets']):
   sp.run([sdk/'lean','-DwarningAsError=true','-o',s.with_suffix('.olean'),s.with_suffix('.lean')],cwd=w,env=env,check=True)
  else:
   for e,h in z['facets'].items():
    a1=Path(str(src/s)+e);dest=Path(str(w/s)+e);assert sha(a1)==h
    if not dest.exists():
     try:os.link(a1,dest)
     except OSError:shutil.copyfile(a1,dest)
 fs={e:sha(Path(str(w/s)+e))for e in z['facets']}
 if fs!=z['facets']:diff.add(n)
 ed={str(Path(y).relative_to(w).with_suffix('')).replace('/','.'):sha(Path(y)) for y in sp.check_output([sdk/'lean','--deps',s.with_suffix('.lean')],cwd=w,env=env,text=True).splitlines() if Path(y).is_relative_to(w)}
 assert set(ed)==set(z['direct']) and all(actual[k]['facets']['.olean']==h for k,h in ed.items()),n
 lines=f.read_text().splitlines();actual[n]={**z,'source':sha(f),'physical':len(lines),'nonblank':sum(bool(l.strip())for l in lines),'facets':fs,'direct':ed}
with gzip.open(w/'actual-placement.gz','wt')as g:json.dump(actual,g,sort_keys=True)
assert actual==json.load(gzip.open(p/'actual-placement.gz'))
sp.run([sdk/'leanchecker','TemporaryPlacement'],cwd=w,env=env,check=True)
result=sp.check_output([sdk/'lean',p/'PlaceCases.lean'],cwd=data,env=env)
assert result==(p/'placement-cases.log').read_bytes();print(result.decode(),end='')
print('source/actual bindings',len(actual),'affected',sorted(diff))
