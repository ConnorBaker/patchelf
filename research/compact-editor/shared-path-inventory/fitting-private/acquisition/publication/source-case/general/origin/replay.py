"""Build the underlying general-reader certificate once, then reuse its product and proof imports."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
general = runpy.run_path(str(HERE.parent/'replay.py'))
source = general['source']

def verify(work, editor):
    check = runpy.run_path(str(HERE/'case.py'))['check']
    env = dict(os.environ, LEAN_PATH=str(work)+':'+str(editor/'.lake/build/lib/lean'))
    shutil.copyfile(HERE/'Origin.lean', work/'Origin.lean')
    run = source.base.run
    run('lean','-DwarningAsError=true','-o','Origin.olean','Origin.lean',cwd=work,env=env)
    run('leanchecker','Origin',cwd=work,env=env)
    check(work,editor,env,source.pkg,lambda *args: source.probe(work,env,*args))

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--batteries',type=Path,default=Path.home()/'Packages/mathlib4/.lake/packages/batteries')
    args = p.parse_args()
    args.product = None
    with TemporaryDirectory(prefix='patchelf-origin-proof-') as temp:
        work = Path(temp)
        general['run'](work,args)
        verify(work,work/'editor')
