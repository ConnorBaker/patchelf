from pathlib import Path
import json,hashlib,subprocess
w=Path(__file__).parent;p=Path('/tmp/patchelf-production-parent-independent-uqwbe2k_');repo='/home/connorbaker/Packages/patchelf-lean-rebased';sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest();m=json.load(open(w/'built.json'));sel=json.load(open(w/'source-selection.json'));checks=0;projectChecks=0
for n,r in m.items():
 assert r['exit']==0 and r['warning_free'];assert sha(Path(r['source']))==r['source_sha256']==sel['modules'][n]['sha256']
 for q,h in r['actual_dependencies'].items():assert sha(Path(q))==h,(n,q,'actual import changed');checks+=1
 for q,h in r['available_artifacts'].items():assert sha(Path(q))==h,(n,q,'prior artifact changed');projectChecks+=1
 for q,h in r['artifacts'].items():assert sha(Path(q))==h,(n,q,'output changed')
# Final integrated git authority must equal the actual compiled sources, allowing only Ordered's declared import projection.
root='c4ea4e6';paths=subprocess.check_output(['git','-C',repo,'ls-tree','-r','--name-only',root,'research/production-cli-parity','research/dynamic-path-window/insertion/placement/comparison/production-removal'],text=True).splitlines();pairs={};sourcechecks=[]
for n,r in m.items():
 if n.startswith('Independent'):continue
 candidates=[q for q in paths if q.endswith('/'+n+'.lean')]
 candidates=[q for q in candidates if '/typed-dynamic-evidence/' not in q and '/comparison/' not in q] or candidates
 if len(candidates)!=1:raise ValueError((n,candidates))
 q=candidates[0];data=subprocess.check_output(['git','-C',repo,'show',root+':'+q]);original=hashlib.sha256(data).hexdigest()
 if n=='Ordered':data=b'import OriginalFields\n'+data.split(b'\n',1)[1]
 assert hashlib.sha256(data).hexdigest()==r['source_sha256'],(n,q,'final git source differs');sourcechecks.append({'module':n,'path':q,'original_git_sha256':original,'compiled_sha256':r['source_sha256']})
(w/'final-git-source-check.json').write_text(json.dumps({'root':root,'modules':sourcechecks},indent=2)+'\n');out={'status':'pass','parent_audit_sha256':sha(p/'parent-audit.json'),'compiled_research_modules':len(m),'actual_import_artifact_comparisons':checks,'recorded_available_project_artifact_comparisons':projectChecks,'final_git_source_checks':len(sourcechecks),'built_manifest_sha256':sha(w/'built.json'),'source_selection_sha256':sha(w/'source-selection.json')};(w/'binding-audit.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
