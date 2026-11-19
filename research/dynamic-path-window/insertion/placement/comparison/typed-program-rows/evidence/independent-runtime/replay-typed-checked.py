#!/usr/bin/env python3
"""Replay the actual typed public entry against the pinned parent CLI cases."""
import argparse,hashlib,json,os,pathlib,subprocess,tempfile
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser(description=__doc__)
for n in ['parent-bundle','build','typed-driver','lake','mathlib']:ap.add_argument('--'+n,required=True,type=pathlib.Path)
a=ap.parse_args();a.parent_bundle=a.parent_bundle.resolve();a.build=a.build.resolve();a.lake=a.lake.resolve();a.mathlib=a.mathlib.resolve();a.typed_driver=a.typed_driver.resolve();m=json.loads((a.parent_bundle/'manifest.json').read_text());tests=json.loads((a.parent_bundle/'tests.json').read_text());r=json.loads((a.build/'result.json').read_text());assert r['status']=='pass';assert sha(a.typed_driver)==r['sources']['TypedRunInsertion']['source_sha256']
for n,v in r['sources'].items():assert sha(a.build/'olean'/(n+'.olean'))==v['artifact_sha256']
for f,h in tests['fixtures'].items():assert sha(a.parent_bundle/f)==h
assert all(v['sha256']==r['sources'][n]['source_sha256']for n,v in m['modules'].items())
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str(a.build/'olean')
def external(cmd):return subprocess.check_output(cmd,cwd=a.mathlib,env=env,text=True).strip()
assert m['lean_commit']in external([str(a.lake),'env','lean','--version']);assert external(['git','rev-parse','HEAD'])==m['mathlib_commit']
out=pathlib.Path(tempfile.mkdtemp(prefix='typed-checked-replay-'));results=[]
for c in tests['cases']:
 src=a.parent_bundle/c['fixture'];dst=out/(c['name']+'.elf');p=subprocess.run([str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(a.typed_driver),str(src),str(dst),c['mode'],c['text']],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=120)
 item={'name':c['name'],'input_sha256':sha(src),'mode':c['mode'],'text':c['text'],'exit':p.returncode,'stdout':p.stdout,'stderr':p.stderr};(out/(c['name']+'.json')).write_text(json.dumps(item,indent=2)+'\n')
 assert p.returncode==c['exit']and p.stdout==''and p.stderr==(c['diagnostic']+'\n'if c['diagnostic']else''),item
 if c['exit']==0:item['output_sha256']=sha(dst);assert item['output_sha256']==c['sha256'],item
 else:assert not dst.exists(),item
 assert sha(src)==tests['fixtures'][c['fixture']];results.append(item);print('PASS typed checked '+c['name'],flush=True)
report={'status':'pass','cases':results,'typed_driver_sha256':sha(a.typed_driver),'parent_manifest_sha256':sha(a.parent_bundle/'manifest.json'),'call_path':'TypedRunInsertion.main -> TypedGapInsertion.realize or roundTrip -> step -> actual typed constructor -> actual readBoundary and existing certify','scope':'21 pinned existing public CLI controls; no universal success/equivalence claim'};(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
