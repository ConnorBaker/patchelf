#!/usr/bin/env python3
"""Replay c92 from an authenticated complete 14769 mixed-proof parent; no native build."""
import argparse,gzip,hashlib,json,os,pathlib,shutil,subprocess as sp,tempfile
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--parent',type=pathlib.Path,required=True);p.add_argument('--sdk',type=pathlib.Path,required=True);a=p.parse_args();a.repo=a.repo.resolve();a.parent=a.parent.resolve();a.sdk=a.sdk.resolve();P=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
parent=json.load(gzip.open(P/'combined-parent.json.gz'));pin=(P/'combined-commit').read_text().strip()
with tempfile.TemporaryDirectory(prefix='section-readings-combined-') as tmp:
 R=pathlib.Path(tmp);W=R/'combined';W.mkdir()
 for k,row in parent.items():
  f=pathlib.Path(k.replace('.','/'))
  facets={'.lean':row['source'],'.olean':row['artifact'],**row.get('facets',{})}
  for ex,h in facets.items():
   src=a.parent/f.with_suffix(ex);assert src.is_file() and sha(src)==h,(k,ex)
   dst=W/f.with_suffix(ex);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
 # Validate all inherited direct compilation bindings before any change.
 assert all(parent[n]['artifact']==h for r in parent.values() for n,h in r['deps'].items())
 for n in ['combined-commit','combined-parent.json.gz','combined-reverse.json','combined-product-reverse.json','full-product-graph.json','extra-source-closure.json']:
  shutil.copyfile(P/n,R/n)
 for n in ['combined-build.py','combined-audit.py','combined-product-audit.py','combined-extras.py']:
  shutil.copyfile(P/n,R/n)
 def git(path):return sp.check_output(['git','-C',a.repo,'show',pin+':'+path])
 (R/'version').write_bytes(git('version'))
 (W/'Patchelf/Elf/GrowEOF.lean').write_bytes(git('lean/Patchelf/Elf/GrowEOF.lean'))
 for k in json.load(open(P/'extra-source-closure.json')):
  f=pathlib.Path(k.replace('.','/')+'.lean');(W/f).parent.mkdir(parents=True,exist_ok=True);(W/f).write_bytes(git('lean/'+str(f)))
 env=dict(os.environ,PROOF_SDK=str(a.sdk.resolve()),PROOF_REPO=str(a.repo.resolve()),LEAN_PATH=str(W),PATH=str(a.sdk.resolve())+':'+os.environ['PATH'])
 def run(cmd,cwd=R):sp.run(cmd,cwd=cwd,env=env,check=True)
 for script in ['combined-build.py','combined-product-audit.py','combined-audit.py','combined-extras.py']:run(['python3',script])
 for k in ['Acceptance','PublicationCases']:
  shutil.copyfile(P/(k+'.lean'),W/(k+'.lean'))
 run([a.sdk/'lean','-DwarningAsError=true','-o','Acceptance.olean','Acceptance.lean'],W)
 for n,row in json.load(open(P/'combined-fixtures.json')).items():
  b=gzip.decompress((P/'inputs'/(n+'.gz')).read_bytes());assert hashlib.sha256(b).hexdigest()==row['sha256'];(R/n).write_bytes(b)
 log=sp.check_output([a.sdk/'lean','-DwarningAsError=true','-o','PublicationCases.olean','PublicationCases.lean'],cwd=W,env=env,text=True)
 assert sorted(log.splitlines())==sorted((P/'combined-joint-cases.log').read_text().splitlines())
 for line in (P/'combined-outputs.sha256').read_text().splitlines():
  h,n=line.split();assert sha(R/pathlib.Path(n).name)==h,n
 for n,row in json.load(open(P/'combined-fixtures.json')).items():assert sha(R/n)==row['sha256']
 run([a.sdk/'leanchecker','Patchelf.Main','OriginalCommand','Acceptance','Patchelf'],W)
 # Verify extra product/test clients against the very same freshly selected closure.
 for k in json.load(open(P/'extra-source-closure.json')):
  f=pathlib.Path(k.replace('.','/'));out=sp.check_output([a.sdk/'lean','--deps',f.with_suffix('.lean')],cwd=W,env=env,text=True)
  for line in out.splitlines():
   d=pathlib.Path(line)
   if d.is_relative_to(W):assert d.is_file(),line
 for k in ['Historical','Comparison']:
  shutil.copyfile(P/(k+'.lean'),W/(k+'.lean'))
  run([a.sdk/'lean','-DwarningAsError=true','-o',k+'.olean',k+'.lean'],W)
 run([a.sdk/'leanchecker','Comparison'],W)
 print('PASS:223 public graph,15 extra clients,97 acceptance statements,5 literal commands,10 source controls; auto-cleaned')
