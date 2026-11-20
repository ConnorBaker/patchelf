"""Remove a path using only the present file and compare both freshly selected meanings."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ('inputs', 'imports', 'mathlib', 'lake', 'out'):
    parser.add_argument('--' + key, type=Path, required=True)
args = parser.parse_args()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
env = {k: v for k, v in os.environ.items() if k in ('PATH','HOME','LANG','LC_ALL','TMPDIR','ELAN_HOME')}
env['LEAN_PATH'] = str(args.imports.resolve())

def run(cli, *params, ok=True):
    result = subprocess.run([args.lake.resolve(), 'env', 'lean', '--run', cli, *params],
                            cwd=args.mathlib, env=env, capture_output=True, text=True, timeout=180)
    assert (result.returncode == 0) == ok and 'warning:' not in result.stderr + result.stdout, result
    return (result.stdout if ok else result.stderr).strip()

def read(path):
    data = run(here.parent / 'runtime-symbol-runpath-choice/SymbolRunpathMain.lean', 'read', path)
    return ast.literal_eval(data.replace('true','True').replace('false','False'))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def dynamic(data):
    assert data[:6] == b'\x7fELF\x02\x01'
    off, = struct.unpack_from('<Q', data, 32)
    n, = struct.unpack_from('<H', data, 56)
    ds = [struct.unpack_from('<IIQQQQQQ', data, off + 56*i) for i in range(n)]
    dyn, = (d for d in ds if d[0] == 2)
    pos, size = dyn[2], dyn[5]
    tags = [struct.unpack_from('<Q',data, pos+i)[0] for i in range(0,size,16)]
    return dict(root=pos,capacity=size,live=tags.index(0))

pins = ['1b8bd6dd0910e630c355ab5125dbda987917decc40e411be2e36c0d2a211f1bf',
        'a08d891d9f421b443a55a17d67090169c56a760787b10c40d98a919b69e50886',
        'e59f6384db71a7c26102e274717a01dbae947fb0f36c9cc1dc2312301bcb3653',
        '92e89542b0aed9cd2b74f48fcc56fc869f3bff84ee2f5eddcf4fed5e025c1795']
cli = here/'sources/IndependentRemovalMain.lean'
results = []
for i, expected in enumerate(pins):
    src = (args.inputs/f'case-{i}.elf').resolve()
    before = src.read_bytes()
    assert sha(before) == expected
    target = out/f'removed-{i}.elf'
    policy = run(cli,src,target)
    assert policy.endswith('.trailing' if i < 2 else '.leading')
    after = target.read_bytes()
    assert src.read_bytes() == before
    old, new = read(src), read(target)
    assert len(old[0]) == 1 and new == ([],old[1],old[2])
    oldDyn, newDyn = dynamic(before), dynamic(after)
    assert oldDyn | {'live': oldDyn['live']-1} == newDyn
    marker = bytes(old[0][0][1]) + b'\0'
    results.append(dict(source=expected, output=sha(after), policy=policy, old=oldDyn, new=newDyn,
                        path=old[0], retained=old[1], names=len(old[2]), names_sha256=sha(repr(old[2]).encode()),
                        marker_count_before=before.count(marker),marker_count_after=after.count(marker)))
sentinel = out/'sentinel'
sentinel.write_bytes(b'preserve existing destination')
refused = run(cli,out/'removed-3.elf',sentinel,ok=False)
assert sentinel.read_bytes() == b'preserve existing destination'
# The public meaning has no row-position constraint. Swap the leading path with
# the adjacent nonpath, preserving occurrence order within both projections.
source = (args.inputs/'case-3.elf').resolve()
data = bytearray(source.read_bytes())
off = dynamic(data)['root']
data[off:off+32] = data[off+16:off+32] + data[off:off+16]
middle = out/'interior.elf'
middle.write_bytes(data)
assert read(middle) == read(source)
interior_refusal = run(cli,middle,sentinel,ok=False)
assert sentinel.read_bytes() == b'preserve existing destination'
print(json.dumps({'cases':results,'absent_input_refusal':refused,
                  'interior':{'input':sha(data),'same_common_meaning':True,'refusal':interior_refusal}},indent=2))
