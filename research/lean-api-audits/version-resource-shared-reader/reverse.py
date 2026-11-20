from pathlib import Path
import re,json,subprocess as sp,os
import argparse
p=argparse.ArgumentParser()
p.add_argument('--candidate',type=Path,required=True,help='patched Lean source directory')
p.add_argument('--donor',type=Path,required=True,help='exact built 055b7bcb Lean source directory')
p.add_argument('--out',type=Path,required=True)
p.add_argument('--lean',type=Path,required=True)
a=p.parse_args()
R=a.candidate.resolve(); B=a.donor.resolve(); D=a.out.resolve(); D.mkdir(parents=True,exist_ok=True)
SDK=a.lean.resolve()
paths={'Patchelf.'+str(p.relative_to(R/'Patchelf')).replace('/','.').removesuffix('.lean'):p for p in (R/'Patchelf').rglob('*.lean')}
parents={m:re.findall(r'^(?:public |meta |private )*import (Patchelf[\w.]*)\b',p.read_text(),re.M)for m,p in paths.items()}
needed=set()
def visit(m):
 if m in needed:return
 needed.add(m)
 for p in parents[m]:visit(p)
visit('Patchelf.Main'); changed={'Patchelf.Elf.PathVersionNeeds','Patchelf.Elf.MappedPathSet'}; selected=[]
def order(m):
 for p in parents[m]:
  if p in needed and p not in selected:order(p)
 if m not in selected:selected.append(m)
order('Patchelf.Main')
for m in selected:
 if m not in changed and not any(p in changed for p in parents[m]):continue
 changed.add(m);p=paths[m];rel=m.replace('.','/');out=D/(rel+'.olean');out.parent.mkdir(parents=True,exist_ok=True)
 setup=json.loads((B/'.lake/build/ir'/(rel+'.setup.json')).read_text())
 # Preserve exact suffixes explicitly.
 for n,arts in setup['importArts'].items():
  if n in changed:
   old=json.loads((B/'.lake/build/ir'/(rel+'.setup.json')).read_text())['importArts'][n]
   setup['importArts'][n]=[str(D/(n.replace('.','/')+str(a).split(n.replace('.','/'))[-1]))for a in old]
 f=D/(m+'.setup.json');f.write_text(json.dumps(setup));log=D/(m+'.log')
 cmd=[str(SDK),'-DwarningAsError=true',str(p),'-o',str(out),'-c',str(D/(m+'.c')),'--setup',str(f)]
 with log.open('w')as o:q=sp.run(cmd,cwd=R,stdout=o,stderr=sp.STDOUT)
 print(m,q.returncode,flush=True)
 if q.returncode:raise SystemExit(q.returncode)
(D/'modules.json').write_text(json.dumps(sorted(changed),indent=2))
