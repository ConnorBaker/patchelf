"""Compile the additive standalone removal sources over the verified three-policy build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
for key in ('parent','lake','mathlib','out'):
    parser.add_argument('--'+key, required=True, type=Path)
a = {k:v.resolve() for k,v in vars(parser.parse_args()).items()}
here = Path(__file__).resolve().parent
pins = json.loads((here/'build-pins.json').read_text())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
env = {k:v for k,v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR','ELAN_HOME')}
assert 'b35cb10cf2ce' in subprocess.check_output([a['lake'],'env','lean','--version'],cwd=a['mathlib'],env=env,text=True)
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a['mathlib'],text=True).strip()=='25af27fb7047bced697eba2c9c7932584be12c21'
assert json.loads((a['parent']/'result.json').read_text())['status'] == 'pass'
a['out'].mkdir(parents=True,exist_ok=False)
imports = a['out']/'imports'; imports.mkdir()
for module,expected in pins['parent'].items():
    obj = a['parent']/'imports'/(module+'.olean')
    assert digest(obj)==expected,module
    shutil.copyfile(obj,imports/obj.name)
compiler = here.parent/'trailing-path-removal/compile-leaf.py'
assert digest(compiler) == pins['compiler']
records = {}
for mod,expected in pins['modules'].items():
    root = here.parent/'removal-capacity' if mod=='FixedRemovalMeaning' else here
    source = root/'sources'/(mod+'.lean')
    assert digest(source)==expected,mod
    record = json.loads(subprocess.check_output([sys.executable,compiler,a['out'],mod,source,a['lake'],a['mathlib']],env=env,text=True))
    assert record['status']=='pass',record
    records[mod] = {'source':expected,'artifact':digest(imports/(mod+'.olean')),'owned':record['owned']}
(a['out']/'result.json').write_text(json.dumps({'status':'pass','fresh':records},indent=2)+'\n')
print(imports)
