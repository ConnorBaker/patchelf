#!/usr/bin/env python3
"""Rebuild affected Lean imports through Main, without generating/linking C.
Parent imports must be an independently consistent exact d08b074f closure.
The destination must not exist. No parent artifact is modified.
"""
import argparse,json,os,re,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('lean',type=Path);p.add_argument('parent_imports',type=Path);p.add_argument('cli_imports',type=Path);p.add_argument('destination',type=Path);a=p.parse_args()
root=Path(__file__).resolve().parents[3]/'lean';a.destination.mkdir();art=a.destination/'imports';shutil.copytree(a.parent_imports,art)
mods={'.'.join(f.relative_to(root).with_suffix('').parts):f for f in root.rglob('*.lean') if '.lake' not in f.parts}
deps={m:[x for x in re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)',f.read_text(),re.M) if x in mods] for m,f in mods.items()}
changed={'Patchelf.Elf.ResolutionCache'}
while True:
 more=changed|{m for m,d in deps.items() if changed.intersection(d)}
 if more==changed:break
 changed=more
order=[];seen=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 for d in deps[m]:visit(d)
 if m in changed:order.append(m)
visit('Patchelf.Main')
env={**os.environ,'LEAN_PATH':str(art.resolve())+':'+str(a.cli_imports.resolve())}
with (a.destination/'build.log').open('w') as log:
 for m in order:
  print(m,flush=True);print(m,file=log,flush=True)
  out=art/Path(*m.split('.')).with_suffix('.olean')
  for suffix in ['.olean','.olean.private','.olean.server','.ir']:
   out.with_suffix(suffix).unlink(missing_ok=True)
  subprocess.run([str(a.lean.resolve()),'-DwarningAsError=true',str(mods[m].relative_to(root)),'-o',str(out.resolve())],cwd=root,env=env,stdout=log,stderr=log,check=True)
(a.destination/'reverse.json').write_text(json.dumps(order,indent=2)+'\n')
