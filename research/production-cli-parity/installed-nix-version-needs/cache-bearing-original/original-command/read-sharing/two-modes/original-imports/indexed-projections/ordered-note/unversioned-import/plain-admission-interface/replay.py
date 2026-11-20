from pathlib import Path
from argparse import ArgumentParser
import hashlib,json,subprocess,os,shutil
p=ArgumentParser()
p.add_argument('--repo',type=Path,required=True);p.add_argument('--lib',type=Path,required=True)
p.add_argument('--out',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);a=p.parse_args()
root=Path(__file__).resolve().parent;d=a.out.resolve();d.mkdir(exist_ok=False);r=json.loads((root/'reference.json').read_text())
(d/'CrossCompatible.lean').write_bytes(subprocess.check_output(['git','-C',a.repo,'show',r['commit']+':'+r['file']]))
assert hashlib.sha256((d/'CrossCompatible.lean').read_bytes()).hexdigest()==r['source']
for f in (root/'source').glob('*.lean'):shutil.copy(f,d/f.name)
bin=a.sdk.resolve()/'bin';env=dict(os.environ,PATH=str(bin)+os.pathsep+os.environ['PATH'],LEAN_PATH=str(d)+os.pathsep+str(a.lib.resolve()))
for n in ['CrossCompatible','SourcePairWitness','OriginalRoles','OriginalAdmission']:
    subprocess.run([bin/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=d,env=env,check=True)
for n in ['OriginalRoles','OriginalAdmission']:subprocess.run([bin/'leanchecker',n],cwd=d,env=env,check=True)
