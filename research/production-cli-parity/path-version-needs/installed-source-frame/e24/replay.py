"""Verify the frozen source cohort against an already built production commit."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('sdk','production','imports','work'):
 p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--original-cli',type=Path);p.add_argument('--original-lib',type=Path)
a=p.parse_args();dest=a.work.resolve();dest.mkdir(parents=True,exist_ok=False);here=Path(__file__).resolve().parent
source=here/'source';sdk=a.sdk.resolve();prod=a.production.resolve();imports=a.imports.resolve()
pins=json.loads((here/'sources.json').read_text())
def digest(x):return hashlib.sha256(x.read_bytes()).hexdigest()
for n,r in pins.items():
 if r['owner']=='research':continue
 assert digest(prod/(n.replace('.','/')+'.lean'))==r['sha256'],n
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,(dest,imports))))
def run(cmd):return subprocess.run(cmd,cwd=dest,env=env,check=True,capture_output=True,text=True)
for n in ('Frame','SectionSupport','RuntimeSupport','DemandSupport','Certify','Run','Compare'):
 f=source/(n+'.lean');assert digest(f)==pins[n]['sha256'];shutil.copy2(f,dest/f.name)
 result=run([sdk/'bin/lean','-j1','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
 assert 'sorryAx' not in result.stdout;print(result.stdout, end='',flush=True)
for k,f in [('cli',a.original_cli),('lib',a.original_lib)]:
 if f is None:continue
 inp=json.loads((here/'observations/inputs.json').read_text())[k]
 assert digest(f)==inp['sha']
 result=run([sdk/'bin/lean','--run','Run.lean',f.resolve(),inp['requests']['last-dir']['suffix'],k+'.out'])
 assert result.stdout==(here/'observations'/(k+'.log')).read_text()
 print(result.stdout,end='',flush=True)
