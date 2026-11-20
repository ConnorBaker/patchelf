"""Rebuild the complete original-source theorem and challenge a new ordinary output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

a = argparse.ArgumentParser()
for arg in ['sdk','production','tool','work','original-cli','original-lib']:
    a.add_argument('--'+arg,type=Path,required=True)
a = a.parse_args()
here=Path(__file__).resolve().parent
w=a.work.resolve(); w.mkdir(parents=True,exist_ok=False)
run=subprocess.run
digest=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
previous=here.parent/'ordinary8d'
old=json.loads((previous/'native.json').read_text())
pins=json.loads((here/'native.json').read_text())
assert digest(a.tool)==pins['tool']
# The prior replay checks the source of every product and research module.
overlay=w/'overlay'; overlay.mkdir()
shutil.copytree(here.parent/'ordinary5ca',overlay/'ordinary5ca')
for d in ['ordinary055','055b','virtual','e24']:
    (overlay/d).symlink_to(here.parent/d,target_is_directory=True)
q=overlay/'ordinary5ca'
shutil.copyfile(previous/'source/ImportFrame.lean',q/'source/ImportFrame.lean')
inventory=json.loads((q/'sources.json').read_text())
for patch in [previous,here]:
    inventory.update(json.loads((patch/'changed-pins.json').read_text()))
(q/'sources.json').write_text(json.dumps(inventory))
for ident,orig in [('cli',a.original_cli),('lib',a.original_lib)]:
    assert digest(orig)==old[ident]['source']
    run([a.tool,'--set-rpath',old[ident]['request'],'--output',w/ident,orig],check=True)
    assert digest(w/ident)==pins[ident]['ordinary']
proof=w/'proof'
run([sys.executable,q/'replay.py','--sdk',a.sdk,'--production',a.production,'--work',proof,
     '--original-cli',a.original_cli,'--ordinary-cli',w/'cli','--original-lib',a.original_lib,'--ordinary-lib',w/'lib'],check=True)
run([sys.executable,previous/'elect-wrong-version.py',w/'cli',w/'poison'],check=True)
assert digest(w/'poison')==pins['cli']['poison']
env=os.environ|{'LEAN_PATH':str(proof/'imports')}
for mod,args in [('Which',[a.original_cli,w/'poison',old['cli']['request']]),
                 ('Rescue',[a.original_cli,old['cli']['request'],w/'cli',w/'poison',w/'rescue'])]:
    output=subprocess.check_output([a.sdk/'bin/lean','-j1','-DwarningAsError=true','--run',
                                     previous/(mod+'.lean'),*args],text=True,env=env)
    assert output==(here/(mod.lower()+'.log')).read_text()
    print(output,end='')
assert digest(w/'rescue')==pins['cli']['rescued']
for label,src in [('cli',a.original_cli),('lib',a.original_lib)]:
    out=w/(label+'-fallback')
    run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','--run',here/'Fallback.lean',
         src,old[label]['request'],out],check=True,env=env)
    assert digest(out)==pins[label]['fallback']
