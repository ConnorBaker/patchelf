from pathlib import Path
import os,subprocess,json,hashlib,tempfile,argparse
p=argparse.ArgumentParser()
for k in ['lake','mathlib','imports','sources','fixtures','true','metadata','out']:p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True);w=Path(tempfile.mkdtemp(prefix='newtext-controls-',dir=a.out.resolve()));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
expected=json.load(open(a.metadata))['fixtures']
for n,h in expected.items():assert sha(a.fixtures/n)==h,(n,sha(a.fixtures/n),h)
assert sha(a.true)=='a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88'
env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','TMPDIR','LANG','LC_ALL','ELAN_HOME']};env['LEAN_PATH']=str(a.imports.resolve())
cases=[('ordinary','apt.elf','$ORIGIN/lib',True),('occupied','occupied-tail.elf','$ORIGIN/lib',False),('retained-empty','retained-empty-at-new-text.elf','$ORIGIN/lib',False),('equal-nul-policy','equal-terminal-nul.elf','$ORIGIN/lib',False),('too-long','apt.elf','x'*2048,False),('ordinary-true',None,'$ORIGIN/lib',False),('no-spare','no-spare.elf','$ORIGIN/lib',False),('existing-path','existing-path.elf','$ORIGIN/lib',False),('some-empty','apt.elf','',True),('numeric-literal','numeric-literal-1691.elf','$ORIGIN/lib',True)]
records=[]
for label,name,text,accept in cases:
 src=(a.fixtures/name) if name else a.true;before=src.read_bytes();out=w/(label+'.elf');assert out.resolve()!=src.resolve();runs=[]
 for mod,args in [('SingleSourceResourcesMain',[src,text]),('SingleSourceMain',[src,out,text])]:
  source=a.sources/(mod+'.lean');cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(source.resolve())]+list(map(str,args))
  r=subprocess.run(cmd,cwd=a.mathlib.resolve(),env=env,capture_output=True,text=True,timeout=120)
  runs.append({'module':mod,'source_sha256':sha(source),'command':cmd,'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr});assert 'warning:' not in r.stdout+r.stderr
 assert src.read_bytes()==before
 assert runs[0]['exit']==0,(label,runs)
 assert ('resources=true' in runs[0]['stdout'])==accept,(label,runs)
 assert (runs[1]['exit']==0)==accept,(label,runs)
 assert out.exists()==accept
 if label=='ordinary':assert sha(out)=='a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886'
 records.append({'case':label,'source_sha256':hashlib.sha256(before).hexdigest(),'request_utf8_hex':text.encode().hex(),'expected_accept':accept,'runs':runs,'target_sha256':sha(out) if out.exists() else None})
 (w/'partial.json').write_text(json.dumps(records,indent=2)+'\n')
(w/'report.json').write_text(json.dumps({'status':'pass','cases':records},indent=2)+'\n');print(w/'report.json')
