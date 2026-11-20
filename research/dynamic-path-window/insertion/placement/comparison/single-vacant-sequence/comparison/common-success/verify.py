import argparse, pathlib, json, gzip, hashlib, subprocess, os, re
p=argparse.ArgumentParser()
for k in ('lake','mathlib','imports','output'): p.add_argument('--'+k,required=True)
a=p.parse_args(); here=pathlib.Path(__file__).resolve().parent
out=pathlib.Path(a.output).resolve(); out.mkdir(parents=True,exist_ok=False)
imports=pathlib.Path(a.imports).resolve(); sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
expected=json.loads(gzip.decompress((here/'parent-artifacts.json.gz').read_bytes()))
assert all((imports/f).is_file() and sha(imports/f)==s for f,s in expected.items()),'parent artifact mismatch'
env=os.environ.copy(); env['LEAN_PATH']=str(out)+':'+str(imports)
commands=[]
for source,flags in [('CommonReadings.lean',['-o',str(out/'CommonReadings.olean')]),('Audit.lean',[])]:
    cmd=[str(pathlib.Path(a.lake).resolve()),'env','lean','-DmaxHeartbeats=200000','-DwarningAsError=true','--root='+str(here),*flags,str(here/source)]
    r=subprocess.run(cmd,cwd=pathlib.Path(a.mathlib).resolve(),env=env,text=True,capture_output=True)
    (out/(source+'.log')).write_text(r.stdout+r.stderr)
    assert r.returncode==0,(source,r.stdout,r.stderr)
    commands.append({'source':source,'source_sha256':sha(here/source),'command':cmd,'exit':r.returncode})
log=(out/'Audit.lean.log').read_text()
axioms={a.strip() for g in re.findall(r'depends on axioms: \[([^]]*)\]',log) for a in g.split(',')}
assert axioms <= {'propext','Classical.choice','Quot.sound'},axioms
report={'status':'PASS','fresh_modules':1,'fresh_audit':1,'parent_artifact_matches':len(expected),'axioms':sorted(axioms),'commands':commands,'artifact_sha256':sha(out/'CommonReadings.olean')}
(out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='commands'}))
