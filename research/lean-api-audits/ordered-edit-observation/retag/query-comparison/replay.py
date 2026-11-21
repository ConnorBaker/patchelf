"""Replay on the five source/output pairs produced by the parent retag experiment."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
fixtures, sdk, lower = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
expected = json.loads((here.parent / 'results.json').read_text())
with tempfile.TemporaryDirectory() as work:
    w = Path(work)
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ['PATH'], LEAN_PATH=os.pathsep.join([work, str(lower)]))
    def run(argv):
        return subprocess.run(argv, cwd=here, env=env, text=True, capture_output=True)
    def ok(argv):
        p = run(argv)
        if p.returncode:
            raise RuntimeError(p.stdout + p.stderr)
        return p.stdout.strip()
    result = {'kernel': ok([sdk/'lean','-DwarningAsError=true','-o',w/'Query.olean','Query.lean'])}
    ok([sdk/'leanchecker','Query'])
    result['cases'] = {}
    cases = [sdk/'lean','-DwarningAsError=true','--run','Cases.lean']
    for entry in expected:
        key = entry['case']
        src, out = fixtures/key, fixtures/(key+'.out')
        for path, digest in [(src, entry['source']), (out, entry['output'])]:
            assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        trial = run(cases + [src,out])
        if key.startswith('package-'):
            assert trial.returncode == 0, trial.stdout + trial.stderr
        else:
            assert trial.returncode and 'runtime path stop requires AArch64 ET_DYN' in trial.stderr, trial.stderr + trial.stdout
        result['cases'][key] = (trial.stdout+trial.stderr).strip()
    b = bytearray((fixtures/'package-separate').read_bytes())
    section_table, = struct.unpack_from('<Q',b,40)
    stride, _, shstrndx = struct.unpack_from('<HHH',b,58)
    names, name_len = struct.unpack_from('<QQ',b,section_table+shstrndx*stride+24)
    spelling = b.index(b'.dynstr\0',names,names+name_len)+1
    b[spelling] = ord('b')
    mutant = w/'changed-section-name'
    mutant.write_bytes(b)
    result['changed_pool_name'] = ok(cases + ['name-gap',mutant])
    print(json.dumps(result, indent=2))
