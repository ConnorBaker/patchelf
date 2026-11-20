#!/usr/bin/env python3
import argparse,pathlib,json,hashlib,subprocess,os
p=argparse.ArgumentParser()
for n in ['lean','source','imports','out']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();q=pathlib.Path(__file__).resolve().parent;out=a.out.resolve();out.mkdir(parents=True,exist_ok=True)
if any(out.iterdir()):raise SystemExit('output must be empty')
rows=json.loads((q/'cost.json').read_text())['rows'];imports=a.imports.resolve();source=a.source.resolve();hashes={}
for row in rows:
 rel=row['module'].replace('.','/');f=source/(rel+'.lean');assert hashlib.sha256(f.read_bytes()).hexdigest()==row['sha256']
 for artifact in (imports/pathlib.Path(rel).parent).glob(pathlib.Path(rel).name+'.*'):
  if artifact.is_file():hashes[str(artifact)]=hashlib.sha256(artifact.read_bytes()).hexdigest()
env=dict(os.environ,LEAN_PATH=str(out)+':'+str(imports));report=[]
for name,args in [('build',['-DwarningAsError=true','-DmaxHeartbeats=200000','-R',str(q),'-o',str(out/'Indexed.olean'),str(q/'Indexed.lean')]),('audit',['-DwarningAsError=true',str(q/'Audit.lean')]),('controls',['--run',str(q/'Controls.lean')])]:
 r=subprocess.run([str(a.lean.resolve()),*args],env=env,text=True,capture_output=True);(out/(name+'.log')).write_text(r.stdout+r.stderr);report.append(dict(name=name,exit=r.returncode));(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
 if r.returncode:raise SystemExit(name+' failed')
assert all(hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()==h for f,h in hashes.items())
print('PASS: one fresh candidate leaf, two source-index/order laws,24 format cases+alias/MIPS/NULL counters; parent unchanged')
