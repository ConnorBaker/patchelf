#!/usr/bin/env python3
"""Replay actual archived and added source predicates on distinct alias inputs."""
import argparse,hashlib,json,os,pathlib,subprocess,tempfile
p=argparse.ArgumentParser(description=__doc__)
for n in ['parent-bundle','build','evidence','late-alias','mem-alias','lake','mathlib']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();r=json.loads((a.build/'result.json').read_text());m=json.loads((a.build/'input-manifest.json').read_text());assert r['status']=='pass'
for n,v in r['sources'].items():assert sha(a.build/'olean'/(n+'.olean'))==v['artifact_sha256']
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str(a.build.resolve()/'olean');assert m['lean_commit']in subprocess.check_output([str(a.lake),'env','lean','--version'],cwd=a.mathlib,env=env,text=True);assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==m['mathlib_commit'];out=pathlib.Path(tempfile.mkdtemp(prefix='typed-domain-replay-'));records=[]
for name,src,h in [('late-alias',a.late_alias,'282a9ce713f1bcbe91c149c1f7226cd4d034ff377ea1e89b8bb62abbbcc31cf0'),('mem-alias',a.mem_alias,'4c707aa5807bba967e4f015b8e638aad27107ac83ebc51d275d1e5f03951108e')]:
 assert sha(src)==h
 for module in ['PresealProbe','SourceLoadCompatibilityCheck']:
  file=(a.parent_bundle/m['modules'][module]['file'])if module=='SourceLoadCompatibilityCheck'else a.evidence/module/(module+'.lean');assert sha(file)==m['modules'][module]['sha256'];q=subprocess.run([str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(file),str(src),'xxxxxxxx'],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=180);record={'name':name,'input_sha256':h,'request':'xxxxxxxx','module':module,'exit':q.returncode,'stdout':q.stdout,'stderr':q.stderr};records.append(record);assert q.returncode==0 and not q.stderr,record
  assert ('allSourcePremises='+('true'if name=='late-alias'else'false')if module=='PresealProbe'else'memory='+('true'if name=='late-alias'else'false'))in q.stdout,record
 assert sha(src)==h
(out/'report.json').write_text(json.dumps({'status':'pass','records':records,'scope':'SourceLoadCompatibilityCheck belongs to185; PresealProbe is separately compiled retained extension from same Git snapshot. Finite source qualification is distinct from public output success.'},indent=2)+'\n');print(out/'report.json')
