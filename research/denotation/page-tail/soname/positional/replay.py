"""Exercise the real selected native. Supply an authentic Flags prefix and SDK for both positional leaves."""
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

home = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('native', type=Path)
p.add_argument('--sdk', type=Path)
p.add_argument('--flat', type=Path)
args = p.parse_args()
assert bool(args.sdk) == bool(args.flat)
receipt = json.loads((home/'receipt.json').read_bytes())
digest = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(args.native)==receipt['native']
os.umask(0o002)
with tempfile.TemporaryDirectory(prefix='positional-soname-') as td:
    trial = Path(td)
    (trial/'old').symlink_to(args.native.resolve())
    with tarfile.open(home/'../mixed/fixtures.tar.gz') as stream:
        (trial/'duplicate').write_bytes(stream.extractfile('duplicate').read())
    assert digest(trial/'duplicate')==receipt['duplicate']
    run = lambda cmd,**kw: subprocess.run(cmd, cwd=trial, check=True, **kw)
    def inspect(script,label):
        run([sys.executable,home/script,trial,label])
        target=json.loads(gzip.decompress((home/(label+'.json.gz')).read_bytes()))
        assert json.loads((trial/(label+'.json')).read_bytes())==target
    inspect('grid.py','old')
    run([sys.executable,home/'profiles.py',trial])
    assert json.loads((trial/'profiles.json').read_bytes())==json.loads(gzip.decompress((home/'profiles.json.gz').read_bytes()))
    assert digest(trial/'ET_EXEC')==receipt['etExecOriginal']
    def check_exec(label):
        text=run([sys.executable,home/'type.py',trial,label],capture_output=True,text=True).stdout
        assert text==(home/('et-'+label+'.log')).read_text()
    check_exec('old')
    if args.flat:
        sdk=args.sdk.resolve();flat=args.flat.resolve()
        assert digest(sdk/'lean')==receipt['sdkSHA']
        ledger=home/receipt['ledger'];assert digest(ledger)==receipt['ledgerSHA']
        env=os.environ|{'LEAN_PATH':str(flat)+os.pathsep+str(trial),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
        for n,data in json.loads(gzip.decompress(ledger.read_bytes()))['modules'].items():
            if n=='Patchelf.Main':continue
            src=flat/Path(*n.split('.')).with_suffix('.lean')
            assert digest(src)==data['sourceSHA'],src
            for ext,sha in data['facets'].items():
                assert digest(src.with_suffix(ext))==sha,(n,ext)
        for leaf,label in [('Trial','current'),('Whole','whole')]:
            shutil.copy2(home/(leaf+'.lean'),trial)
            run([sdk/'lean','-DwarningAsError=true','-o',leaf+'.olean',leaf+'.lean'],env=env)
            run([sdk/'leanchecker',leaf],env=env)
            wrapper=trial/label
            wrapper.write_text('#!/bin/sh\nexec "$POSITIONAL_SDK"/lean -DwarningAsError=true --run "$POSITIONAL_TRIAL"/'+leaf+'.lean "$@"\n')
            wrapper.chmod(0o755)
            os.environ.update(LEAN_PATH=str(flat),POSITIONAL_SDK=str(sdk),POSITIONAL_TRIAL=str(trial))
            inspect('grid.py',label)
        check_exec('whole')
        actual=run([sdk/'lean','-DwarningAsError=true',home/'Check.lean'],capture_output=True,text=True,env=env).stdout
        assert actual==(home/'axioms.log').read_text()
    print('Native evidence verified.' if not args.flat else 'Native and both compiled positional handlers verified.')
