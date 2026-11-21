"""Rebuild both GrowEOF proofs and the candidate's actual encoder client from Git."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / '.git').exists())
args = argparse.ArgumentParser(description=__doc__)
args.add_argument('--sdk', type=Path, required=True, help='Lean 4.29.1 distribution root')
sdk = args.parse_args().sdk.resolve() / 'bin'
record = json.loads((here/'bindings.json').read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    lib = root/'lib'
    lib.mkdir()
    env = dict(os.environ, PATH=str(sdk)+':'+os.environ['PATH'], LEAN_PATH=str(lib))
    def run(*cmd):
        return subprocess.check_output(cmd, env=env, cwd=root)
    for phase in ('baseline', 'candidate', 'client'):
        rev = record['base' if phase=='baseline' else 'product']
        for name,claim in record[phase].items():
            rel=Path(*name.split('.'))
            f=(root/'src'/rel).with_suffix('.lean')
            f.parent.mkdir(parents=True,exist_ok=True)
            f.write_bytes(run('git','-C',repo,'show',rev+':lean/'+str(rel.with_suffix('.lean'))))
            assert sha(f)==claim['source'],name
            deps=run(sdk/'lean','--deps',f).decode().splitlines()
            hashes=[sha(Path(dep)) for dep in deps]
            assert hashes==list(claim['imports'].values()),name
            obj=(lib/rel).with_suffix('.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            run(sdk/'lean','-DwarningAsError=true','--root=src','-o',obj,f)
            assert sha(obj)==claim['olean'] and sha(obj.with_suffix('.ir'))==claim['ir'],name
        mod='Patchelf.Elf.'+('Encoder' if phase=='client' else 'GrowEOF')
        run(sdk/'leanchecker',mod)
        proof='EncoderAudit.lean' if phase=='client' else 'Audit.lean'
        assert run(sdk/'lean','-DwarningAsError=true',here/proof).decode()==record['axioms'][proof]
    print('Verified both GrowEOF kernels, all selected compiler bindings, identical runtime IR and encoder client.')
