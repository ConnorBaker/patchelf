"""Test catalogue parsing/reuse; supplied imports must already be source-consistent."""
import argparse, hashlib, json, subprocess, sys
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--lake',required=True,type=Path);p.add_argument('--mathlib',required=True,type=Path);p.add_argument('--imports',required=True,type=Path);p.add_argument('--out',required=True,type=Path);a=p.parse_args()
base=Path(__file__).resolve().parents[1];out=a.out.resolve();out.mkdir(exist_ok=False)
modules=json.loads((base/'primary/manifest.json').read_text())['modules'];imports=a.imports.resolve()
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
records={n:{'source_sha256':m['sha256'],'artifact_sha256':sha(imports/(n+'.olean'))}for n,m in modules.items()}
# This schema-only adapter is not independent evidence of parent consistency.
parent=out/'established-source-catalogue.json';parent.write_text(json.dumps({'sources':records}))
def run(name,parent,oleans):
 cmd=[sys.executable,str(base/'build.py'),'--lake',str(a.lake.resolve()),'--mathlib',str(a.mathlib.resolve()),'--out',str(out/name),'--parent-result',str(parent),'--parent-olean',str(oleans)]
 r=subprocess.run(cmd,text=True,capture_output=True)
 return {'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr}
sources=run('sources-schema',parent,imports);assert sources['exit']==0,sources
own=out/'sources-schema/result.json';modules_result=run('modules-schema',own,out/'sources-schema/imports');assert modules_result['exit']==0,modules_result
for name in ('sources-schema','modules-schema'):
 r=json.loads((out/name/'result.json').read_text());assert len(r['modules'])==len(modules)
 assert all(m['status']=='reused-whole-source-transitive-identity'for m in r['modules'].values())
both=out/'ambiguous.json';both.write_text(json.dumps({'sources':records,'modules':records}));ambiguous=run('ambiguous',both,imports);assert ambiguous['exit']!=0 and 'exactly one sources or modules' in ambiguous['stderr']
bad=json.loads(parent.read_text());next(iter(bad['sources'].values()))['artifact_sha256']='0'*64
wrong=out/'wrong-artifact.json';wrong.write_text(json.dumps(bad));mismatch=run('wrong-artifact',wrong,imports);assert mismatch['exit']!=0
(out/'report.json').write_text(json.dumps({'status':'pass','scope':'catalogue format and source/artifact identity controls only; no new parent-consistency or proof-build claim','modules':len(modules),'sources_schema':sources,'own_modules_schema':modules_result,'ambiguous_schema':ambiguous,'wrong_artifact':mismatch},indent=2)+'\n');print(out/'report.json')
