"""Rebuild elected patched units and every recorded reverse import in the isolated suite product."""
import argparse,gzip,json,subprocess,sys,hashlib
from pathlib import Path
p=argparse.ArgumentParser()
for k in ['stage','repo']:p.add_argument(k,type=Path)
p.add_argument('old');p.add_argument('new');a=p.parse_args()
d=a.stage;repo=a.repo;project=d/'product';lib=project/'lean/.lake/build'
def git(*cmd):return subprocess.check_output(['git','-C',repo,*cmd])
def sha(f):return hashlib.file_digest(f.open('rb'),'sha256').hexdigest()
old=json.loads(gzip.decompress((d/'packet/bindings.json.gz').read_bytes()))
assert old['source']==a.old and old['native']==sha(lib/'bin/patchelf')
names=git('diff','--name-only',a.old,a.new,'--','lean','version').decode().splitlines()
assert names and all(k.startswith('lean/Patchelf/') and k.endswith('.lean') for k in names),names
units={k[5:-5].replace('/','.') for k in names};affected=sorted(units|{k for k,v in old['setups'].items() if units.intersection(v['imports'])})
assert all(k in old['setups'] for k in affected) and 'Patchelf.Main' in affected
for k,expected in old['sources'].items():assert sha(project/k)==expected
for k in names:(project/k).write_bytes(git('show',a.new+':'+k))
removed={}
for unit in affected:
 rel=unit.replace('.','/')
 for stem in [lib/'ir'/rel,lib/'lib/lean'/rel]:
  for f in stem.parent.glob(stem.name+'.*'):
   if f.is_file():removed[str(f.relative_to(project))]=sha(f);f.unlink()
for f in (lib/'bin').glob('patchelf*'):removed[str(f.relative_to(project))]=sha(f);f.unlink()
(d/'inc-inputs.json').write_text(json.dumps(dict(old=a.old,new=a.new,changed=names,reverse=affected,removed=removed),indent=2)+'\n')
print(len(affected),len(removed),affected)
