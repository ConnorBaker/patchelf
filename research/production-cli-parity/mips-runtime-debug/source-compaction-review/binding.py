"""Check inherited current build bindings against actual setup-selected Lean artifacts and pinned source."""
import subprocess,json,hashlib,sys
from pathlib import Path
p=Path(sys.argv[1]).resolve(); out=Path(sys.argv[2])
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
mods={};hashed={};entries=0
for f in sorted((p/'.lake/build/ir').rglob('*.setup.json')):
 setup=json.loads(f.read_text()); m=setup['name']
 if m!='Patchelf' and not m.startswith('Patchelf.'):continue
 src=p/(m.replace('.','/')+'.lean')
 assert subprocess.check_output(['git','-C',p,'show','68a28ee6:lean/'+src.relative_to(p).as_posix()])==src.read_bytes()
 arts={}
 for name,files in setup.get('importArts',{}).items():
  if name!='Patchelf' and not name.startswith('Patchelf.'):continue
  for file in files:
   loc=Path(file)
   target=(p/'.lake/build/lib/lean')/(name.replace('.','/') + loc.name.removeprefix(name.split('.')[-1]))
   assert target.is_file() and loc.is_file()
   for a in (target,loc):
    if a not in hashed:hashed[a]=sha(a)
   assert hashed[target]==hashed[loc],(f,name,loc,target)
   arts.setdefault(name,[]).append(hashed[target]);entries+=1
 mods[m]={'source':sha(src),'setup':sha(f),'context':arts}
out.write_text(json.dumps(dict(modules=len(mods),setupArtifactBindings=entries,sha256=hashlib.sha256(json.dumps(mods,sort_keys=True).encode()).hexdigest()),indent=2))
