from pathlib import Path
import sys,os,subprocess,json,gzip,concurrent.futures
t=Path.cwd();base=t/'lean';r=json.loads(gzip.decompress((Path(__file__).parent/'bindings.json.gz').read_bytes()));del r['Rights']
sel={'Patchelf/Elf/ClassPathSlot','Patchelf/Elf/ClassPlacement'}
while 1:
 x=sel|{m for m,v in r.items() if sel&set(v['direct'])}
 if x==sel:break
 sel=x
for m in sel:
 p=base/(m+'.lean')
 if p.is_symlink():
  b=p.read_bytes();p.unlink();p.write_bytes(b)
 for suffix in ['.olean','.olean.private','.olean.server','.ir']:
  p=base/(m+suffix)
  if p.is_symlink():p.unlink()
env=dict(os.environ,LEAN_PATH=str(base)); sdk=Path(os.environ['SDK'])/'bin/lean'
def build(m):
 p=subprocess.run([sdk,'-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=base,env=env,text=True,capture_output=True)
 if p.returncode:print(m,p.stdout+p.stderr,flush=True);raise RuntimeError(m)
todo=set(sel)
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
 while todo:
  ready=[m for m in todo if not todo.intersection(r[m]['direct'])]
  list(pool.map(build,ready));todo.difference_update(ready)
print('verified fresh product modules',len(sel))
