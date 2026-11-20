from pathlib import Path
import argparse,subprocess,os,gzip,hashlib,json,shutil
p=argparse.ArgumentParser();p.add_argument('--sdk',type=Path,required=True);p.add_argument('--imports',action='append',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);p.add_argument('--loader',type=Path);p.add_argument('--driver',type=Path);p.add_argument('--library-path');a=p.parse_args()
H=Path(__file__).resolve().parent;D=a.stage.resolve();D.mkdir(parents=True,exist_ok=True)
b=gzip.decompress((H/'original.so.gz').read_bytes());assert hashlib.sha256(b).hexdigest()=='c724a1194d8979fddfa730bccfe7bbef0ed96b5746d6d4cb3b2594f37a91c321';(D/'original.so').write_bytes(b)
for name in ['generate.py','Compare.lean','FixedPageCover.lean']:shutil.copyfile(H/name,D/name)
subprocess.run(['python3',D/'generate.py','--source',D/'original.so'],check=True)
e=os.environ.copy();e['LEAN_PATH']=':'.join(str(x.resolve()) for x in [D]+a.imports)
for argv,log in [(['-DwarningAsError=true','-o','FixedPageCover.olean','FixedPageCover.lean'],'fixed.log'),(['-DwarningAsError=true','-o','Compare.olean','Compare.lean'],'strict-compare.log'),(['--run','Compare.lean',str(D/'source.so'),str(D/'target.so')],'compare.log')]:
 r=subprocess.run([a.sdk/'bin/lean']+argv,cwd=D,env=e,capture_output=True,text=True);(D/log).write_text(r.stdout+r.stderr);assert r.returncode==0,(log,r.returncode)
expected=json.loads((H/'generation.json').read_text());assert json.loads((D/'generation.json').read_text())==expected
if a.loader:
 assert a.driver and a.library_path
 results={}
 for n in ['source','target']:
  r=subprocess.run([a.loader,'--inhibit-cache',a.driver,D/(n+'.so')],capture_output=True,text=True,env={'LD_LIBRARY_PATH':a.library_path,'LC_ALL':'C'},timeout=20);results[n]={'exit':r.returncode,'stdout':r.stdout,'stderr':r.stderr};assert r.returncode==0 and r.stdout=='1671982262\n'
 (D/'native.json').write_text(json.dumps(results,indent=2))
print('strict cover theorem, actual parsed five-world split observations, raw query and optional native controls PASS')
