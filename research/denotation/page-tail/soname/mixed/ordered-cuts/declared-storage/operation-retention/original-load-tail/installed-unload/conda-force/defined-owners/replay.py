"""Replay from two genuine package originals and the pinned upstream executable.
Optional old/owner/binding paths are compiled Lean module roots, in that order.
"""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REC = json.loads((HERE / 'receipt.json').read_text())


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, cwd, **kw):
    result = subprocess.run(args, cwd=cwd, capture_output=True, **kw)
    if result.returncode:
        raise RuntimeError((args, result.stdout, result.stderr))
    return result.stdout


def main():
    upstream, libgcc, libffi, *tiers = [Path(x).resolve() for x in sys.argv[1:]]
    assert sha(upstream) == REC['upstreamBinary']
    with tempfile.TemporaryDirectory(prefix='defined-owner-') as temp:
        d = Path(temp)
        for i, src in [('12',libgcc),('36',libffi)]:
            data = REC['packages'][i]
            assert sha(src) == data['sha']
            shutil.copyfile(src,d/(i+'-original'))
            run([upstream,'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',i+'-upstream',i+'-original'],d)
            assert sha(d/(i+'-upstream')) == data['upstreamSHA']
        sites = run([sys.executable,HERE/'inspect.py',d],d)
        assert json.loads(sites) == json.loads((HERE/'sites.json').read_text())
        run([sys.executable,HERE/'controls.py',d],d)
        run(['cc','-Wall','-Wextra','-O2',HERE/'slots.c','-ldl','-o','slots'],d)
        env = {k:v for k,v in os.environ.items() if k not in ('LD_PRELOAD','LD_LIBRARY_PATH')}
        for i,data in REC['packages'].items():
            assert sha(d/(i+'-stale')) == data['staleSHA']
            for kind in ('original','upstream','stale'):
                result = run([d/'slots',d/(i+'-'+kind),d/(i+'.sites')],d,env=env,text=True)
                assert result.splitlines() == data['live']
        if tiers:
            assert len(tiers) == 3
            checks=(HERE/'checks.txt').read_text().splitlines()
            for script in ('Guard.lean','Owners.lean'):
                shutil.copyfile(HERE/script,d/script)
            for name,tier in zip(('old','owner','binding'),tiers):
                env=dict(os.environ,LEAN_PATH=str(tier))
                got=run(['lean','--run','Guard.lean',*checks],d,env=env,text=True)
                assert got.splitlines()==REC[name]
                if name!='old':
                    expected=REC[name+'Controls']
                    pairs=[line.split(' ')[0] for line in expected]
                    got=run(['lean','--run','Owners.lean',*pairs],d,env=env,text=True)
                    assert got.splitlines()==expected
        print('Both genuine originals, all 45 relocated addresses and both stale-index controls reproduced.')


if __name__ == '__main__':
    main()
