"""Use SDK bin and the bound 86f63c64f plain product interfaces."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sdk,lib = (Path(s).resolve() for s in sys.argv[1:])
here = Path(__file__).resolve().parent
for name, row in json.loads((here/'bindings.json').read_text()).items():
    base = lib.joinpath(*name.split('.'))
    for ext, h in row['facets'].items():
        assert hashlib.sha256(base.with_suffix(ext).read_bytes()).hexdigest() == h, (name,ext)
    blob = subprocess.check_output(['git','show','18a66998a:lean/'+name.replace('.','/')+'.lean'],cwd=here)
    assert hashlib.sha256(blob).hexdigest() == row['sourceSHA'], name
with tempfile.TemporaryDirectory(prefix='dense-fallback-') as tmp:
    d = Path(tmp)
    env = os.environ | {'LEAN_PATH':os.pathsep.join((tmp,str(lib))),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    for name in ('Dense','Test','Audit'):
        shutil.copyfile(here/(name+'.lean'),d/(name+'.lean'))
    def run(*args):
        return subprocess.check_output(args,cwd=d,env=env)
    run(sdk/'lean','-DwarningAsError=true','-o','Dense.olean','Dense.lean')
    run(sdk/'leanchecker','Dense')
    assert run(sdk/'lean','-DwarningAsError=true','Test.lean') == (here/'controls.log').read_bytes()
    print(run(sdk/'lean','Audit.lean').decode().strip())
