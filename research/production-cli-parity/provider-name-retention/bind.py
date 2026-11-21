from pathlib import Path
import subprocess,os,hashlib
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def changed(repo,sdk,layer,rows,pin):
 mods=['Patchelf.Elf.MixedPathSpelling','Patchelf.CLI.Flags','Patchelf.Main']
 for n in mods:
  f=Path(n.replace('.','/')+'.lean');p=layer/f
  assert p.read_bytes()==subprocess.check_output(['git','-C',repo,'show',pin+':lean/'+str(f)])
  deps={}
  for line in subprocess.check_output([sdk/'lean','--deps',f],cwd=layer,env={**os.environ,'LEAN_PATH':str(layer)},text=True).splitlines():
   q=Path(line)
   if q.is_relative_to(layer):deps['.'.join(q.relative_to(layer).with_suffix('').parts)]=digest(q)
  assert set(deps)==set(rows[n]['direct'])
  lines=p.read_text().splitlines()
  rows[n]=dict(source=digest(p),artifact=digest(p.with_suffix('.olean')),direct=deps,physical=len(lines),nonblank=sum(bool(x.strip())for x in lines),facets={ext:digest(p.with_suffix(ext)) for ext in ['.ir','.olean.private','.olean.server']})
 for n,r in rows.items():
  for k,h in r['direct'].items():assert rows[k]['artifact']==h,(n,k)
 return rows
def cone(rows):
 seen=set()
 def visit(n):
  if n in seen:return
  seen.add(n)
  for k in rows[n]['direct']:visit(k)
 visit('Patchelf.Main')
 return {k:v for k,v in rows.items() if k in seen}
