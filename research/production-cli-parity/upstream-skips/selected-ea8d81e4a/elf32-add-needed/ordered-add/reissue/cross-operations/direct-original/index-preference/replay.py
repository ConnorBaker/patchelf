#!/usr/bin/env python3
from pathlib import Path
import argparse,json,gzip,hashlib,tempfile,tarfile,os,shutil,subprocess as sp
P=Path(__file__).resolve().parent;ap=argparse.ArgumentParser();ap.add_argument('--lower',type=Path,required=True);ap.add_argument('--sdk',type=Path,required=True);ap.add_argument('--selected-native',type=Path,required=True);ap.add_argument('--report',type=Path);a=ap.parse_args();a.lower=a.lower.resolve();a.sdk=a.sdk.resolve();a.selected_native=a.selected_native.resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(a.selected_native)=='067601fe6bf08e48011667eed3a5ceebbdb197ee18c867fd518e5008cb175f9d'
base=json.load(gzip.open(P/'new.gz','rt'));alt=json.load(gzip.open(P/'alt.gz','rt'));result={}
with tempfile.TemporaryDirectory(prefix='index-preference-',dir=a.lower.parent)as temp:
 W=Path(temp)
 for n,x in base.items():
  f=Path(n.replace('.','/'))
  for ext,h in {'.lean':x['source'],**x['facets']}.items():
   src=(a.lower/f).with_suffix(ext);assert sha(src)==h,(n,ext)
   dst=(W/'alt'/f).with_suffix(ext);dst.parent.mkdir(parents=True,exist_ok=True);os.link(src.resolve(),dst)
 with tarfile.open(P/'inputs-outputs.tar.gz')as t:t.extractall(W,filter='data')
 for n in ['Generate.lean','Observe.lean','Run.lean','version']:shutil.copyfile(P/n,W/n)
 f=W/'alt/Patchelf/CLI/Flags.lean';f.unlink();f.write_bytes(gzip.decompress((P/'Flags.preference.lean.gz').read_bytes()));assert sha(f)==alt['Patchelf.CLI.Flags']['source']
 env=dict(os.environ,LEAN_PATH=str(W/'alt'),PATH=str(a.sdk)+':'+os.environ['PATH'])
 for n in ['Patchelf.CLI.Flags','Patchelf.Main']:
  f=Path(n.replace('.','/')+'.lean')
  for ext in ['.olean','.olean.private','.olean.server','.ir']:(W/'alt'/f).with_suffix(ext).unlink(missing_ok=True)
  z=sp.run([a.sdk/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=W/'alt',env=env,capture_output=True);assert z.returncode==0,z.stdout+z.stderr
 for src in ['witnessed','witnessed-plain']:
  result[src]={}
  for label in ['selected','new','alt']:
   dst=W/(label+'-'+src);dst.write_bytes(b'SENTINEL');dst.chmod(0o640);before=sha(W/src)
   args=['--replace-needed','libbar.so','libfoo.so','--output',str(dst),str(W/src)]
   if label=='selected':cmd=[str(a.selected_native),*args]
   else:cmd=[str(a.sdk/'lean'),'--run',str(W/'Run.lean'),*args]
   env['LEAN_PATH']=str(a.lower if label=='new'else W/'alt');z=sp.run(cmd,cwd=W,env=env,capture_output=True);assert sha(W/src)==before
   result[src][label]=dict(rc=z.returncode,stderr=z.stderr.decode(),sha=sha(dst),size=dst.stat().st_size,mode=oct(dst.stat().st_mode&511))
   oracle=json.load(open(P/('selected.json'if label=='selected'else'results.json'if label=='new'else'alternate-results.json')))
   expected=oracle[src]if label=='selected'else oracle[src][label]
   assert result[src][label]['sha']==expected.get('sha',expected.get('output')) and z.returncode==expected['rc'],(src,label,result[src][label],expected)
 env['LEAN_PATH']=str(W/'alt');z=sp.run([a.sdk/'lean','--run',W/'Observe.lean','witnessed','alt-witnessed'],cwd=W,env=env,capture_output=True);assert z.returncode==0;assert 'objectsEqual=true' in z.stdout.decode()and 'guard=Except.ok ()'in z.stdout.decode();result['observation']=z.stdout.decode()
 result['temporaryTierRemoved']=True
if a.report:a.report.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
