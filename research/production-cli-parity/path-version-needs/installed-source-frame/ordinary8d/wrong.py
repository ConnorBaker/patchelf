"""Re-elect a versioned relocation in the current ordinary output and challenge the normal chooser."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

parser=argparse.ArgumentParser()
for name in ('sdk','proof-work','work','tool','original'):
    parser.add_argument('--'+name,type=Path,required=True)
a=parser.parse_args();here=Path(__file__).resolve().parent
proof=a.proof_work.resolve();work=a.work.resolve();work.mkdir(parents=True,exist_ok=False)
source=a.original.resolve();tool=a.tool.resolve();pins=json.loads((here/'native.json').read_text())['cli']
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(source)==pins['source'] and digest(tool)==pins['tool']
normal=work/'ordinary';poison=work/'altered'
subprocess.run([tool,'--set-rpath',pins['request'],'--output',normal,source],check=True)
assert digest(normal)==pins['output']
subprocess.run([sys.executable,here/'elect-wrong-version.py',normal,poison],check=True)
assert digest(poison)==pins['poison']
cmd=[a.sdk.resolve()/'bin/lean','-j1','-DwarningAsError=true','--run']
env=dict(os.environ,LEAN_PATH=str(proof/'imports'))
for name,args,expected in [('Which',[source,poison,pins['request']],'recovery-stage.log'),
                          ('Rescue',[source,pins['request'],normal,poison,work/'rescued'],'wrong-preference.log')]:
    shutil.copyfile(here/(name+'.lean'),work/(name+'.lean'))
    text=subprocess.check_output([*cmd,name+'.lean',*args],env=env,cwd=work,text=True)
    assert text==(here/expected).read_text()
    print(text,end='')
assert digest(work/'rescued')==pins['rescued']
