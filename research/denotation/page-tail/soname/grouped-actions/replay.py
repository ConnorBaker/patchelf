"""Replay the grouped-command effects, opaque package record, IO failure and direct step law."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for flag in ['sdk', 'native', 'upstream', 'base', 'frozen', 'final']:
    parser.add_argument(flag, type=lambda s: Path(s).resolve())
a = parser.parse_args()
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(a.native)=='2c06f848fd7d1d265eee0a40aa4ce70f90815f2d4ca44a3f12550a327725190b'
assert digest(a.upstream)=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
ledger=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
env=os.environ|{'PATH':str(a.sdk)+os.pathsep+os.environ['PATH']}
def run(cmd,w,**kwargs):
    return subprocess.run(cmd,cwd=w,env=env,check=True,**kwargs)
with tempfile.TemporaryDirectory(prefix='patchelf-step-') as temp:
    w=Path(temp)
    (w/'editor').symlink_to(a.native)
    with tarfile.open(here/'inputs.tar.gz') as f:
        f.extractall(w,filter='data')
    (w/'Run.lean').write_text('import Patchelf.CLI.Flags\nopen Patchelf.CLI\ndef main (args : List String) : IO UInt32 := runFlags args false\n')
    wrapper=w/'run-flags'
    wrapper.write_text('#!/bin/sh\nexec "$STEP_SDK"/lean -DwarningAsError=true --run "$STEP_RUN" "$@"\n')
    wrapper.chmod(0o755)
    env.update(STEP_RUN=str(w/'Run.lean'),STEP_SDK=str(a.sdk))
    for mode,tag,holes in [('base','current','old'),('frozen','fixed','frozen'),('final','repaired','repaired')]:
        flat=getattr(a,mode)
        for name,record in ledger[mode].items():
            f=flat/Path(*name.split('.')).with_suffix('.lean')
            assert digest(f)==record['source'],f
            for ext,sha in record['facets'].items(): assert digest(f.with_suffix(ext))==sha,(f,ext)
        work=w/mode;work.mkdir()
        env['LEAN_PATH']=str(work)+os.pathsep+str(flat)
        shutil.copy2(here/'StepTrace.lean',work)
        run([a.sdk/'lean','-DwarningAsError=true','-o','StepTrace.olean','StepTrace.lean'],work)
        run([a.sdk/'leanchecker','StepTrace'],work)
        for leaf,log in [('Library.lean','library.log'),('Audit.lean','audit.log')]:
            actual=run([a.sdk/'lean','-DwarningAsError=true',here/leaf],work,capture_output=True).stdout
            assert actual==(here/log).read_bytes()
        env['LEAN_PATH']=str(flat)
        exe=a.native if mode=='base' else wrapper
        run([sys.executable,here/'trace.py',w,exe,tag],w)
        assert json.loads((w/(tag+'.json')).read_bytes())==json.loads(gzip.decompress((here/(tag+'.json.gz')).read_bytes()))
        run([sys.executable,here/'hole.py',exe,a.native,a.upstream,w/'holes.json'],w)
        assert json.loads((w/'holes.json').read_bytes())==json.loads((here/(holes+'-holes.json')).read_bytes())
        target=w/'refused';target.write_bytes(b'preserve published destination')
        failed=subprocess.run([a.sdk/'lean','-DwarningAsError=true','--run',here/'FailingStream.lean',
            '--set-soname','Z'*40,'--print-needed','--print-rpath','--print-soname','--output',target,
            w/'duplicates/duplicate'],cwd=w,env=env,capture_output=True,text=True)
        receipt=json.loads((here/'stream.json').read_bytes())
        assert (failed.returncode,failed.stdout.splitlines(),failed.stderr,digest(target))==(
            receipt['returnCode'],receipt['attempts'],receipt['stderr'],receipt['destination'])
print('Three kernel checks, 30 ordinary flag commands, 36 package executions, and three failed-stdout traces passed.')
