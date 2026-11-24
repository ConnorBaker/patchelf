"""Rebuild the two source laws against the measured editor interface with Lean 4.36.0-rc2."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
old = here.parents[1]/'foreign-path-inventory/terminal-row/stored-path'
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('library', type=Path, help='editor/.lake/build/lib/lean from 4746a5d2f')
p.add_argument('--batteries', type=Path, default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
args = p.parse_args()
library = args.library.resolve()
assert sha256((library/'Editor/Dynamic.olean').read_bytes()).hexdigest() == 'f3dcf3a8cf63e5023443d1c262944900d11ccce4da16c40b8eb0732cf1adeff5'
with tempfile.TemporaryDirectory() as name:
    w = Path(name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(w,library))))
    def run(*args):
        subprocess.run(args, cwd=w, env=env, check=True)
    tool = 'Batteries/Tactic/OpenPrivate'
    target = w/(tool+'.lean')
    target.parent.mkdir(parents=True)
    target.write_bytes(subprocess.check_output(['git','-C',args.batteries,'show','4af7237d:'+tool+'.lean']))
    for src in ['Page.lean','Stored.lean']:
        shutil.copyfile(old/src, w/src)
    for patch in [old/'singleton.patch',here/'resident.patch']:
        run('patch','--batch','--fuzz=0','-p0','-i',patch)
    shutil.copyfile(here/'Resident.lean',w/'Resident.lean')
    for module in [tool,'Page','Resident']:
        run('lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean')
    (w/'Audit.lean').write_text('import Resident\n#print axioms StoredPath.residentPage\n#print axioms StoredPath.residentRows\n')
    run('lean','-DwarningAsError=true','-o','Audit.olean','Audit.lean')
    run('leanchecker','--fresh','Audit')
