#!/usr/bin/env python3
"""Replay literal unchanged qualifier on pinned Nix files and original four positive controls."""
import argparse,hashlib,json,os,pathlib,signal,subprocess,time
p=argparse.ArgumentParser(description=__doc__)
for k in ['bundle','build','lake','mathlib','positive-input','out']:p.add_argument('--'+k,type=pathlib.Path,required=True)
p.add_argument('--nix-executable',type=pathlib.Path);p.add_argument('--nix-util',type=pathlib.Path);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();b=a.bundle.resolve();r=json.loads((a.build/'result.json').read_text());m=json.loads((b/'manifest.json').read_text());assert r['status']=='pass';assert sha(b/'manifest.json')==json.loads((here/'sources.json').read_text())['selected_manifest_sha256']
for n,v in m['modules'].items():assert sha(b/v['file'])==v['sha256']==r['sources'][n]['source_sha256']and sha(a.build/'olean'/(n+'.olean'))==r['sources'][n]['artifact_sha256']
o=a.out.resolve();o.mkdir(exist_ok=False);env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['LEAN_PATH']=str((a.build/'olean').resolve());report={'status':'running','cases':[],'scope':'Pinned Lean interpreter, no native ELF execution; process exit0 alone is not admission.'}
for i,old in enumerate(json.loads((here/'evidence/optimized-whole-report.json').read_text())['cases']):
 src=([a.nix_executable,a.nix_util][i]or pathlib.Path(old['source'])).resolve();assert sha(src)==old['sha256'];tsv=o/(str(i)+'.tsv');target=o/(str(i)+'.elf');tsv.write_text('\t'.join([old['role'],str(src),'runpath','xxxxxxxx',str(target)])+'\n');cmd=[str(a.lake.resolve()),'env','lean','-DmaxHeartbeats=200000','--run',str(b/'sources/UsefulWitnessMain.lean'),str(tsv)];start=time.monotonic()
 with(o/(str(i)+'.stdout')).open('w')as out,(o/(str(i)+'.stderr')).open('w')as err:
  proc=subprocess.Popen(cmd,cwd=a.mathlib,env=env,stdout=out,stderr=err,start_new_session=True);timed=False
  while True:
   pid,status,usage=os.wait4(proc.pid,os.WNOHANG)
   if pid:break
   if time.monotonic()-start>60:os.killpg(proc.pid,signal.SIGKILL);pid,status,usage=os.wait4(proc.pid,0);timed=True;break
   time.sleep(.05)
  proc.returncode=os.waitstatus_to_exitcode(status)
 stdout=(o/(str(i)+'.stdout')).read_text();stderr=(o/(str(i)+'.stderr')).read_text();case={'input_sha256':sha(src),'command':cmd,'stdout':stdout,'stderr':stderr,'wall_seconds':time.monotonic()-start,'user_seconds':usage.ru_utime,'system_seconds':usage.ru_stime,'peak_rss_kb':usage.ru_maxrss,'exit':proc.returncode,'timeout':timed};report['cases'].append(case);assert not timed and proc.returncode==0 and stdout==old['stdout']and not stderr and not target.exists()and sha(src)==old['sha256'];(o/'report.json').write_text(json.dumps(report,indent=2)+'\n')
subprocess.run(['python3',str(here.parent/'useful-public-insertion/replay-useful.py'),'--bundle',str(b),'--build',str(a.build.resolve()),'--lake',str(a.lake.resolve()),'--mathlib',str(a.mathlib.resolve()),'--input',str(a.positive_input.resolve()),'--out',str(o/'positive')],env=env,check=True)
report['status']='pass';report['positive_report_sha256']=sha(o/'positive/report.json');(o/'report.json').write_text(json.dumps(report,indent=2)+'\n');print(o/'report.json')
