"""Compile the matched WP or core variant on a fresh copy of the verified eleven-module parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
a=argparse.ArgumentParser(description=__doc__)
for k in ('lean','baseline','fixture','out'):
    a.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a.add_argument('--variant',choices=['wp','direct'],default='wp')
a.add_argument('--installed',nargs='*',type=Path,default=[])
p=a.parse_args();root=Path(__file__).resolve().parent
p.out.mkdir(parents=True,exist_ok=False)
src=p.out/'src';imp=p.out/'imports'
shutil.copytree(p.baseline/'src',src);shutil.copytree(p.baseline/'imports',imp)
pins=json.loads((root.parent/'version-needed-aux/build.json').read_text())
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
for n in pins['actual_successor_closure']:
    rel=Path(*n.split('.'));m=pins['modules'][n]
    assert digest((src/rel).with_suffix('.lean'))==m['source_sha256']
    assert digest((imp/rel).with_suffix('.olean'))==m['artifact_sha256']
subprocess.run(['git','apply','--unidiff-zero','--no-index','--unsafe-paths',root/(p.variant+'.patch')],cwd=src,check=True)
env={'LEAN_PATH':str(imp),'PATH':str(p.lean.parent)+':'+os.environ['PATH'],'HOME':os.environ['HOME']}
for n in ('NeededFootprint','NeededStructure','NeededWords','NeededAuxiliary','NeededUseful','NeededUsefulMain'):
    subprocess.run([p.lean,'-j1','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',imp/(n+'.olean'),n+'.lean'],cwd=src,check=True,env=env)
subprocess.run([p.lean,'--run',root/'Imports.lean','NeededUsefulMain'],stdout=(p.out/'compiler-modules.txt').open('w'),env=env,check=True)
import sys
r=subprocess.run([sys.executable,root.parent/'version-needed-aux/replay.py','--lean',p.lean,'--imports',imp,'--fixture',p.fixture,'--out',p.out/'controls','--installed',*p.installed],check=True,text=True,capture_output=True)
got=json.loads(Path(r.stdout.strip()).read_text());known=json.loads(gzip.decompress((root.parent/'version-needed-aux/controls.json.gz').read_bytes()))
assert all(row in known for row in got)
print(f"{len(got)} records matched the baseline")
