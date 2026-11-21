"""Recover the small source graphs, prove the shared construction and compare both original package operations."""
import os
import subprocess as sp
import sys
import tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
repo=Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
prior=here.parent/'wire-validity/replay.py'
with tempfile.TemporaryDirectory(prefix='shared-path-realization-') as tmp:
    d=Path(tmp)
    (d/'build.py').write_bytes(sp.check_output(['git','-C',repo,'show','d8392a31a:'+str(prior.relative_to(repo))]))
    sp.run(['patch','-s','-p1','-i',here/'wire-replay.patch'],cwd=d,check=True)
    sp.run([sys.executable,d/'build.py','--repo',repo,*sys.argv[1:]],
           env=os.environ|{'PATH_REALIZATION_TRIAL':str(here)},check=True)
