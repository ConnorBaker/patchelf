from pathlib import Path
import subprocess,os,json,hashlib,argparse
ap=argparse.ArgumentParser()
for n in ['parent','lean','trial','out']:ap.add_argument('--'+n,type=Path,required=True)
a=ap.parse_args();root=a.parent.resolve();imp=root/'.lake/build/lib/lean';lean=str(a.lean.resolve());env=dict(os.environ,LEAN_PATH=str(imp)+':'+str(root/'.lake/packages/Cli/.lake/build/lib/lean'));seen={};pending=[root/'Patchelf/Main.lean',root/'Patchelf/Elf/NeededSpelling.lean'];external=set()
while pending:
 src=pending.pop();key=str(src.relative_to(root))
 if key in seen:continue
 b=src.read_bytes();seen[key]={'sha256':hashlib.sha256(b).hexdigest(),'physical':len(b.splitlines()),'nonblank':sum(bool(x.strip()) for x in b.splitlines())}
 r=subprocess.run([lean,'--deps',str(src)],cwd=root,env=env,capture_output=True,text=True,check=True)
 for line in r.stdout.splitlines():
  f=Path(line)
  if not f.is_relative_to(imp):
   if f.is_relative_to(root/'.lake/packages/Cli/.lake/build/lib/lean'):external.add(str(f.relative_to(root/'.lake/packages/Cli/.lake/build/lib/lean').with_suffix('.lean')))
   continue
  rel=f.relative_to(imp).with_suffix('.lean');source=root/rel
  if source.is_file():pending.append(source)
  else:external.add(str(rel))
trial=a.trial.read_bytes()
out={'parent':'34c0d7c8fa5f3a738a2b011a3bbff39125b68ee5','method':'recursive lean --deps on frozen parent source; includes meta import declarations; source inventory, not new compilation-binding audit','baseline_roots':['Patchelf/Main.lean','Patchelf/Elf/NeededSpelling.lean'],'project':seen,'external':sorted(external),'baseline_project_modules':len(seen),'baseline_physical':sum(x['physical'] for x in seen.values()),'baseline_nonblank':sum(x['nonblank'] for x in seen.values()),'candidate_additive_modules':1,'candidate_additive_physical':len(trial.splitlines()),'candidate_additive_nonblank':sum(bool(x.strip()) for x in trial.splitlines()),'retired_modules':0,'new_project_dependencies_beyond_candidate':0,'mathlib_dependency_added':False,'measured_performance_claim':False}
a.out.write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='project'})
