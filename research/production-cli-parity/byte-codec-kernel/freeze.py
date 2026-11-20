from pathlib import Path
import hashlib,json,subprocess,re
from collections import defaultdict
base=Path('parent');root=Path('repo/lean')
git=lambda *args:subprocess.check_output(['git','-C','repo',*args]); pre='62f0da2';oldgit=git('ls-tree','-r','--name-only',pre,'lean').decode().splitlines(); total=0
for f in oldgit:
 if f.startswith('lean/') and (f.endswith('.lean') or f.endswith('.c') or f in ('lean/lean-toolchain','lean/lake-manifest.json')):
  assert (base/f[5:]).read_bytes()==git('show',pre+':'+f),f
  total+=1
print('All parent runtime/proof/build inputs',total)
seeds={'Patchelf.Elf.ByteLevel'}
data={}
for path in (base/'.lake/build/ir').rglob('*.setup.json'):
 r=json.loads(path.read_text());data[r['name']]=r
affected=sorted(n for n,r in data.items() if n in seeds or seeds.intersection(r['importArts']))
paths=[p for p in root.rglob('*.lean') if '.lake' not in p.parts];mods={'.'.join(p.relative_to(root).with_suffix('').parts):p for p in paths}
def dep(p):
 return {w for line in p.read_text().splitlines() if (m:=re.match(r'^\s*(?:(?:private|public|meta)\s+)*import\s+(?:all\s+)?([\w. ]+)',line.split('--')[0])) for w in m[1].split() if w in mods}
srcs={n:dep(p) for n,p in mods.items()}; reva=set(seeds)
while (expanded:=reva|{n for n,ds in srcs.items() if ds&reva}) != reva: reva=expanded
assert not set(affected)-reva,(set(affected)-reva)
aux=sorted(reva-set(affected))
for n in affected:
 for tree in ['ir','lib/lean']:
  e=root/'.lake/build'/tree/Path(*n.split('.'))
  for x in e.parent.glob(e.name+'.*'):
   if x.is_file():x.unlink()
for f in (root/'.lake/build/bin').glob('patchelf*'): f.unlink()
Path('affected.json').write_text(json.dumps(dict(lean=affected,extra=aux,parent_checked=total),indent=2)+'\n')
print('closed source reverse+aux',len(affected),aux,flush=True)
