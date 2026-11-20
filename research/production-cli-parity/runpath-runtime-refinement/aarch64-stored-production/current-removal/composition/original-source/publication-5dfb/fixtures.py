"""Reproduce the eight input files from the two immutable source editions."""
import argparse
import hashlib
import json
from pathlib import Path

p = argparse.ArgumentParser()
for key in ('renamed', 'opaque', 'out'):
    p.add_argument('--'+key, type=Path, required=True)
args = p.parse_args()
args.out.mkdir(parents=True, exist_ok=False)
manifest = json.loads(Path(__file__).with_name('inputs.json').read_text())
sources = {kind: getattr(args,kind).read_bytes() for kind in manifest['parents']}
digest = lambda data: hashlib.sha256(data).hexdigest()
assert {k:digest(v) for k,v in sources.items()} == manifest['parents']
names = {'reloc-shared':'relocation-final/source0', 'reloc-separated':'relocation-final/source16',
         'duplicate-interp':'flag-packet/duplicate-interp',
         'empty-load':'flag-packet/empty-incongruent-load'}
for key,case in manifest['cases'].items():
    data = bytearray(sources[case['parent']])
    for index,previous,new in case['bytes']:
        assert data[index] == previous
        data[index] = new
    assert digest(data) == case['sha256']
    target = args.out/names.get(key,key)
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data)
