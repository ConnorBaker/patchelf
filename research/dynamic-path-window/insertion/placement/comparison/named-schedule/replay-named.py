#!/usr/bin/env python3
"""Replay named source-only admission and literal normal public CLI separately."""
import argparse,hashlib,json,os,pathlib,subprocess,tempfile,struct,concurrent.futures
p=argparse.ArgumentParser(description=__doc__)
for n in ['bundle','build','fixtures','cases','lake','mathlib']:p.add_argument('--'+n,required=True,type=pathlib.Path)
a=p.parse_args();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();m=json.loads((a.build/'input-manifest.json').read_text());r=json.loads((a.build/'result.json').read_text());assert r['status']=='pass'
for n,v in r['sources'].items():assert sha(a.build/'olean'/(n+'.olean'))==v['artifact_sha256']
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str(a.build.resolve()/'olean');assert m['lean_commit']in subprocess.check_output([str(a.lake),'env','lean','--version'],cwd=a.mathlib,env=env,text=True);assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,env=env,text=True).strip()==m['mathlib_commit'];out=pathlib.Path(tempfile.mkdtemp(prefix='named-independent-replay-'));cases=json.loads(a.cases.read_text())
def run_case(c):
 src=a.fixtures/c['file'];assert sha(src)==c['sha256'];assert c['request']=={'mode':'runpath','text':'xxxxxxxx','hex':'7878787878787878'};rows=[]
 for module in ['NamedAdmissionMain','TypedRunInsertion']:
  f=a.bundle/m['modules'][module]['file'];assert sha(f)==m['modules'][module]['sha256'];dst=out/(c['name']+'.elf');args=[str(src),'xxxxxxxx']if module=='NamedAdmissionMain'else[str(src),str(dst),'runpath','xxxxxxxx'];q=subprocess.run([str(a.lake),'env','lean','-DmaxHeartbeats=200000','--run',str(f),*args],cwd=a.mathlib,env=env,capture_output=True,text=True,timeout=120);row={'case':c['name'],'module':module,'input_sha256':c['sha256'],'request':c['request'],'exit':q.returncode,'stdout':q.stdout,'stderr':q.stderr}
  (out/(c['name']+'-'+module+'.json')).write_text(json.dumps(row,indent=2)+'\n')
  if module=='NamedAdmissionMain':assert q.returncode==0 and q.stderr==''and q.stdout==c['probe_stdout'],row
  else:
   assert(q.returncode,q.stdout,q.stderr)==(c['public_exit'],c['public_stdout'],c['public_stderr']),row
   if q.returncode==0:
    row['output_sha256']=sha(dst);assert row['output_sha256']==c['public_output_sha256'],row
    if c['name']=='got-header-entry':
     row['source_entry']=struct.unpack_from('<Q',src.read_bytes(),24)[0];row['emitted_entry']=struct.unpack_from('<Q',dst.read_bytes(),24)[0];assert(row['source_entry'],row['emitted_entry'])==(130528,130080)
   else:assert not dst.exists(),row
  rows.append(row)
 assert sha(src)==c['sha256'];print('PASS '+c['name'],flush=True);return rows
rows=[]
with concurrent.futures.ThreadPoolExecutor(max_workers=2)as pool:
 for group in pool.map(run_case,cases):rows.extend(group)
report={'status':'pass','cases':rows,'source_checker_contract':'Source-only sourceAccepts maps pure finite masks over the SAME actual named schedule as emit. c+sourceAccepts=.oktrue proves actual raw construction/header/selectedDYNAMIC address. No target-success input.','public_distinction':'NormalTypedRunInsertion uses actual full existing certify. It accepts controlled e_entry alias that fails stronger HeaderMask; no universal acceptance equivalence or wholeABI claim.','limits':'Probe does not evaluate whole PlacementConditions; independent source placement evidence is separate. Finite acceptance is not general c=>sourceAccepts proof.'};(out/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(out/'report.json')
