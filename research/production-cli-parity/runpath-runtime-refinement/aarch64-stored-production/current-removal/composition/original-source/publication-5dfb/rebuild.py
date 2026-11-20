"""Rebuild the changed research modules against the four-root 5dfb78bf donor."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
p = argparse.ArgumentParser()
for key in ('donor','imports','lib','lean','out'):
    p.add_argument('--'+key,type=Path,required=True)
a = p.parse_args()
here = Path(__file__).resolve().parent
stage = a.out.resolve()
stage.mkdir(parents=True,exist_ok=False)
pins = json.loads((here/'verification.json').read_text())['fresh']
env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[stage,a.imports.resolve(),a.lib.resolve()])))
for name in ('SonameProjection','SonameRelocations','StoredPathRole','RoleWitness'):
    filename = name+'.lean'
    patch = here/(name+'.patch')
    if patch.exists():
        shutil.copyfile(a.donor/filename,stage/filename)
        with patch.open('rb') as src:
            subprocess.run(['patch','-p1'],cwd=stage,stdin=src,check=True)
    else:
        shutil.copyfile(here/filename,stage/filename)
    assert hashlib.sha256((stage/filename).read_bytes()).hexdigest() == pins[name]['source']
    subprocess.run([a.lean.resolve(),'-DwarningAsError=true','-o',name+'.olean',filename],
                   env=env,cwd=stage,check=True)
prior = (a.donor/'SonameRelocations.lean').read_text()
prior = 'import SonameRelocations\n'+prior.replace('def qualifyRelocations','def priorQualifier').replace(
    '#print axioms Patchelf.Research.Soname.qualifyRelocations',
    (here/'old-branch.lean.txt').read_text().rstrip())
mirror = stage/'OldBranch.lean'
mirror.write_text(prior)
identity = json.loads((here/'verification.json').read_text())['old_soname_universal_comparison']
assert hashlib.sha256(mirror.read_bytes()).hexdigest() == identity['source']
subprocess.run([a.lean.resolve(),'-DwarningAsError=true','-o','OldBranch.olean',mirror.name],
               cwd=stage,env=env,check=True)
