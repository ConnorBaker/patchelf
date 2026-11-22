import subprocess as sp,os,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
d=Path.cwd();bundle=Path(sys.argv[1]);git=Path(sys.argv[2]);sdk=Path(sys.argv[3])
def trace(k):
 p=d/(k+'-trace');p.mkdir(exist_ok=True);prefix=d/k
 for x in prefix.rglob('*'):
  if x.is_file() and (x.name.split('.')[0] not in ('Flags','PathOccurrences')) and x.suffix!='.lean':
   z=p/x.relative_to(prefix);z.parent.mkdir(parents=True,exist_ok=True)
   if not z.exists():z.symlink_to(x.resolve())
 for key in ['Patchelf/CLI/PathOccurrences','Patchelf/CLI/Flags']:
  x=Path(key+'.lean')
  s=(d/'new'/x).read_text() if k=='new' else sp.check_output(['git','-C',git,'show','a98d3657d:lean/'+str(x)]).decode()
  if 'PathOccurrences' in key:
   s=s.replace('  let f := v.format','  dbg_trace s!"SHARING {linked}"\n  let f := v.format',1)
  (p/x).parent.mkdir(parents=True,exist_ok=True);(p/x).write_text(s)
  env=dict(os.environ,LEAN_PATH=str(p)+':'+str(prefix))
  sp.run([sdk/'lean','-DwarningAsError=true','-o',key+'.olean',x],cwd=p,env=env,check=True)
 r=sp.run([sdk/'lean','--run',bundle/'Final.lean',d/'alias',p/'out'],env=env,text=True,capture_output=True,check=True)
 (p/'trace.log').write_text(r.stderr)
 assert r.stderr.count('SHARING true') == (8 if k=='new' else 9) and r.stderr.count('SHARING false')==60
 print(k,r.stderr.count('SHARING true'),r.stderr.count('SHARING false'),flush=True)
with ThreadPoolExecutor(2) as ex:list(ex.map(trace,['base','new']))
