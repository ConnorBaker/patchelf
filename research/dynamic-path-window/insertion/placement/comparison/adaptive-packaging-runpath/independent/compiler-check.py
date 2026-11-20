import json,pathlib,subprocess,os,hashlib
w=pathlib.Path(__file__).resolve().parent;d=json.loads((w/'owner-manifest.json').read_text());review=json.loads((w/'ancestry-review.json').read_text());by={str((w/'imports'/(n+'.olean')).resolve()):n for n in d['modules']};env={k:os.environ[k] for k in ['HOME','PATH']};env['LEAN_PATH']=str(w/'imports');fresh={}
for n in review['changed_sources_and_added']:
 cmd=['/home/connorbaker/.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin/lake','env','lean','--deps',str(w/'sources'/(n+'.lean'))];r=subprocess.run(cmd,env=env,cwd='/home/connorbaker/Packages/mathlib4',capture_output=True,text=True,check=True);deps=[by[str(pathlib.Path(p).resolve())] for p in r.stdout.splitlines() if str(pathlib.Path(p).resolve()) in by];assert sorted(deps)==sorted(d['modules'][n]['dependencies']),(n,deps);fresh[n]={'command':cmd,'stdout':r.stdout,'dependencies':deps}
results={}
for root in ['AdaptivePackagingRunpath','AdaptivePackagingMain','AdaptiveUsefulMain']:
 seen=set();todo=[root]
 while todo:
  n=todo.pop()
  if n in seen:continue
  seen.add(n);todo.extend(d['modules'][n]['dependencies'])
 results[root]={'modules':len(seen),'physical':sum(len((w/'sources'/(n+'.lean')).read_text().splitlines()) for n in seen),'nonblank':sum(sum(bool(l.strip()) for l in (w/'sources'/(n+'.lean')).read_text().splitlines()) for n in seen),'members':sorted(seen)}
(w/'compiler-cost-check.json').write_text(json.dumps({'new_or_changed_actual_compiler_graphs':fresh,'unchanged_graph_authority':'independently compiler-checked fixed420, same source/import declarations and transitive-reverse audit','roots':results,'project_meta_inclusion':'compiler --deps authority; all project import edges included; SDK/mathlib excluded'},indent=2)+'\n');print({n:{k:v for k,v in a.items() if k!='members'} for n,a in results.items()})
