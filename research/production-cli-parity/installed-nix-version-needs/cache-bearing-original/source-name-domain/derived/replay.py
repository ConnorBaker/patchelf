"""python replay.py GIT_REPO AUTHENTICATED_F213_BUILD SDK_BIN EMPTY_DIRECTORY"""
from pathlib import Path
import subprocess,sys,json,hashlib
here=Path(__file__).resolve().parent
repo,parent,sdk,work=(Path(arg).resolve() for arg in sys.argv[1:])
work.mkdir(exist_ok=True)
if any(work.iterdir()):raise SystemExit('expected empty work directory')
src=work/'src';src.mkdir()
for n,item in json.loads((here/'routes.json').read_bytes()).items():
 dest=src/(n+'.lean')
 raw=subprocess.check_output(['git','-C',repo,'show',item['source']]) if item['source'] else (here/dest.name).read_bytes()
 dest.write_bytes(raw)
 patch=here/(n+'.patch')
 if patch.exists():subprocess.run(['patch','--silent',dest,patch],cwd=src,check=True)
 assert hashlib.sha256(dest.read_bytes()).hexdigest()==item['sha256'],n
subprocess.run([sys.executable,here/'rebuild.py',src,parent,work/'lib',sdk],check=True)
import os
env=os.environ|{'LEAN_PATH':str(work/'lib')+':'+str(parent/'exact'),'PATH':str(sdk)+':'+os.environ['PATH']}
for n in ['ScalarShape']:
 subprocess.run([sdk/'lean','-DwarningAsError=true','-o',work/'lib'/(n+'.olean'),n+'.lean'],env=env,cwd=src,check=True)
 subprocess.run([sdk/'leanchecker',n],env=env,cwd=work/'lib',check=True)
subprocess.run([sdk/'lean','--run',src/'CoveredCases.lean'],env=env,cwd=src,check=True)
