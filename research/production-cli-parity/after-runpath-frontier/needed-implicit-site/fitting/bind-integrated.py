import hashlib,json,sys,subprocess
from pathlib import Path
from functools import cache

base,stage=repos=[Path(v).resolve() for v in sys.argv[1:]]
targets=['d748161bc5c07c00fa6670ceb18a8d5915fe825c','8101cd114e531b410dc2737e61dfe89b7420d137']
@cache
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(p,*args):return subprocess.check_output(['git','-C',p,*args])
snap=[]
for r,t in zip(repos,targets):
 assert git(r,'rev-parse','HEAD').decode().strip()==t
 files=[s for s in git(r,'ls-files','-z','--','*.lean','*.c','lean-toolchain','lake-manifest.json').decode().split('\0') if s]
 snap.append({s:sha(r/s) for s in files})
 for s in files:assert (r/s).read_bytes()==git(r,'show',t+':lean/'+s)
old,cur=snap
seeds={s[:-5].replace('/','.') for s in cur if s.endswith('.lean') and old.get(s)!=cur[s]}
setup=lambda r:{d["name"]:d for f in (r/'.lake/build/ir').rglob('*.setup.json') for d in [json.loads(f.read_bytes())]}
prior,het=map(setup,repos)
project=lambda root,m,f:root/('.lake/packages/Cli/.lake/build/lib/lean' if m.startswith('Cli.') else '.lake/build/lib/lean')/Path(*m.split('.')[:-1])/Path(f).name
fresh=set(json.loads((stage.parent.parent/'reverse-list.json').read_bytes()))|{'Patchelf.Elf.PathIndexAssignments'}
replay='Patchelf.Elf.ClassPages'
assert {m for m,sa in het.items() if m in seeds or seeds&sa['importArts'].keys()}==fresh|{replay}
records=[]; log=(stage.parent.parent/'joint.log').read_text();assert 'Build completed successfully' in log
for m in sorted(het):
 n=het[m]; rel=Path(*m.split('.'))
 if m in fresh: assert 'Built '+m+' (' in log,m
 elif m==replay:
  assert not seeds&n['importArts'].keys()
  for ext in ['.olean','.olean.server','.olean.private','.ir','.ilean','.c']:
   home=stage/('.lake/build/ir' if ext=='.c' else '.lake/build/lib/lean')
   assert sha(home/Path(str(rel)+ext))==sha(stage.parent.parent/'pages-check'/('ClassPages'+ext))
 else:
  assert not seeds&n['importArts'].keys()
  for ext in ['.olean','.olean.server','.olean.private','.ir','.ilean','.c','.c.o.export','.c.o.noexport']:
   root=('.lake/build/ir' if ext.startswith('.c') else '.lake/build/lib/lean')
   f=base/root/Path(str(rel)+ext);g=stage/root/Path(str(rel)+ext)
   assert f.exists()==g.exists()
   if f.exists():assert sha(f)==sha(g),(m,ext)
 for dep,paths in n['importArts'].items():
  for orig in map(Path,paths):
   elected=project(stage,dep,orig)
   assert sha(orig)==sha(elected),(m,dep,orig)
   if m in fresh: assert orig==elected
   if m not in fresh: assert sha(orig)==sha(project(base,dep,orig)),(m,dep)
   records.append((m,dep,orig.name,sha(elected)))
print(json.dumps(dict(source=targets[1],verifiedBase=targets[0],inputs=len(cur),setups=len(het),fresh=sorted(fresh),independentReplay=replay,reused=len(het)-len(fresh)-1,bindings=len(records),bindingDigest=hashlib.sha256(json.dumps(records).encode()).hexdigest(),binary=sha(stage/'.lake/build/bin/patchelf')),indent=2))
