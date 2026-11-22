"""Replay both universal adapter proofs and the interpreter discriminator."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = runpy.run_path(str(HERE.parent / 'replay.py'))
LEAVES = ['PatchReads','Commute','UniformFamily','UniformScope','Interp','Installed']

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(sdk,tiers,record,installed):
    CORE['replay'](sdk,tiers,False)
    mods=CORE['OLD'] | json.loads((HERE.parent/'bindings.json').read_bytes())
    fixtures=json.loads(gzip.decompress(CORE['FIXTURES'].read_bytes()))
    reports={}
    with tempfile.TemporaryDirectory(prefix='patchelf-pool-readings-') as temp:
        base=Path(temp)/'base'
        base.mkdir()
        def build(t,n,roots,file):
            p=t/(n+'.lean')
            shutil.copyfile(file,p)
            env=os.environ | {'LEAN_PATH':os.pathsep.join(map(str,[t,*roots])),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
            def run(*args):
                return subprocess.check_output(args,cwd=t,env=env,text=True)
            imports=[]
            for l in run(sdk/'lean','--deps',p.name).splitlines():
                dep=Path(l)
                if dep.is_relative_to(sdk.parent):continue
                domain=next(r for r in [t,*roots] if dep.is_relative_to(r))
                j='.'.join(dep.relative_to(domain).with_suffix('').parts)
                assert sha(dep)==mods[j]['facets']['.olean'],(n,j)
                imports.append(j)
            run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',p.name)
            return dict(direct=imports,sourceSHA=sha(p),facets={'.olean':sha(p.with_suffix('.olean'))},
                        physical=len(p.read_bytes().splitlines())),run
        for n in CORE['OWNED'][:-1]:
            g,_=build(base,n,tiers,HERE.parent/(n+'.lean'));assert g==mods[n]
        for mode in ['selected','no-interp']:
            t=Path(temp)/mode;t.mkdir()
            inputRoot=t/'source';inputRoot.mkdir()
            for n in LEAVES:
                shutil.copyfile(HERE/(n+'.lean'),inputRoot/(n+'.lean'))
            if mode=='no-interp':
                subprocess.run(['patch','--quiet','-p0','-i',HERE/'no-interp.patch'],cwd=inputRoot,check=True)
            for n in LEAVES:
                mods[n],run=build(t,n,[base,*tiers],inputRoot/(n+'.lean'))
            run(sdk/'leanchecker',*LEAVES)
            audit=t/'OwnedAudit.lean'
            template="""import Lean
import RUNNER
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  for (name,d) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    if [`PatchReads,`Commute,`UniformFamily,`UniformScope,`Interp,`Installed].contains env.header.moduleNames[i.toNat]! then
      let ax ← collectAxioms name
      if d.isUnsafe || ax.any (fun a => ![`propext,`Classical.choice,`Quot.sound].contains a) then throwError "unexpected declaration {name} {ax}"
      count := count+1
      if d matches .thmInfo _ then proofs := proofs+1
  logInfo m!"{count} owned, {proofs} theorems, standard axioms"
""".strip()
            audits={}
            for runner in ["UniformFamily","UniformScope","Interp","Installed"]:
                audit.write_text(template.replace("RUNNER",runner)+"\n")
                audits[runner]=run(sdk/"lean","-DwarningAsError=true",audit).strip()
            report={'audit':audits,'modules':{n:mods[n] for n in LEAVES}, 'controls':{}}
            if installed and mode=="selected":
                if sha(installed)!="fd9344759be2490eb7f1053ac1bb52924bc54695c420a973b9875bb60863d427":
                    raise ValueError("installed file differs from the measured original")
                printed=run(sdk/"lean","--run","Installed.lean",installed).strip()
                assert printed==(HERE/"installed.txt").read_text().strip()
                print(printed)
            for name,encoded in fixtures.items():
                src=t/(name+'.src');src.write_bytes(base64.b64decode(encoded))
                report['controls'][name]=run(sdk/'lean','--run','UniformScope.lean',src).splitlines()
                if name=='basic':
                    report['typedInterpControl']={'result':run(sdk/'lean','--run','Interp.lean',src).strip(),
                        'sourceSHA':sha(t/'basic.src.interp'), 'stageOutputSHA':sha(t/'basic.src.interp.out')}
            def cost(*roots):
                seen=set()
                def visit(n):
                    if n in seen:return
                    seen.add(n)
                    for j in mods[n]['direct']:visit(j)
                for n in roots:visit(n)
                return dict(modules=len(seen),lines=sum(mods[n]['physical'] for n in seen),
                            edges=sum(len(set(mods[n]['direct'])) for n in seen))
            report['coverageCost']={k:cost(*rs) for k,rs in {'family':['UniformFamily'],'unchangedCaller':['TypedWinner'],
                'callerAndCondition':['TypedWinner','UniformFamily'],'withControls':['TypedWinner','UniformScope','Interp','Installed']}.items()}
            reports[mode]=report
        dest=HERE/'replay.json'
        if record:dest.write_text(json.dumps(reports,indent=2,sort_keys=True)+'\n')
        else:assert json.loads(dest.read_bytes())==reports
        for mode,r in reports.items():print(mode,r['coverageCost'],r['typedInterpControl'])
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path)
    p.add_argument("tiers",type=Path,nargs="+")
    p.add_argument("--record",action="store_true")
    p.add_argument('--installed',type=Path,help='optional hash-bound AArch64 ls control')
    a=p.parse_args()
    replay(a.sdk.resolve(),[t.resolve() for t in a.tiers],a.record,a.installed.resolve() if a.installed else None)
