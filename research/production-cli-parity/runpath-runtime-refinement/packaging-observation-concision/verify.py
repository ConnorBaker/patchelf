"""Check the recorded source and import bindings and compare independent command results."""
from pathlib import Path
from functools import cache
import gzip
import hashlib
import json
import sys

here = Path(__file__).resolve().parent
def read(path):
    data = path.read_bytes()
    return json.loads(gzip.decompress(data) if path.suffix=='.gz' else data)

roots = read(here/'receipts.json.gz')
modules = roots['modules']
parent = here.parent/'bounded-gnu-packaging'
prior = read(parent/'normal-sources.json.gz')
edits = read(here/'edits.json')
assert set(modules) == set(prior) | {n for n in edits if n not in prior}
for name, row in modules.items():
    expected = edits[name]['after'] if name in edits else prior[name]['source']
    assert row['src'] == expected, name
    assert all(digest == modules[dep]['artifact'] for dep,digest in row['direct'].items()), name

@cache
def cone(name):
    return {name}.union(*(cone(d) for d in modules[name]['direct']))

costs = read(here/'costs.json')
for name in ('PackagingAppendMain','PackagingAppendUseful','RehomeSequenceAdmission','InsertionContext','VersionNeedReader'):
    assert len(cone(name))==costs['candidate'][name]['modules']
ordinary = read(here/'ordinary.json.gz')
assert ordinary == read(parent/'original-controls.json.gz')['normal']
assert len(ordinary)==23 and sum(r['accepted'] for r in ordinary.values())==19
acquisition = read(here/'acquisition.json')
assert acquisition == read(parent/'normal-boundary.json')
assert len(acquisition)==6 and sum('files' in r for r in acquisition)==5
owned = roots['audits']
assert set(owned)==set(modules)|set(roots['comparison_sources']), set(modules)-set(owned)
assert all(r['owned']>0 and set(r['axioms'])<={'propext','Quot.sound','Classical.choice'} for r in owned.values())
for name,sha in roots['comparison_sources'].items():
    assert sha==hashlib.sha256((here/(name+'.lean')).read_bytes()).hexdigest()
strict = read(here/'sequence-comparison.json')
assert strict['source']==hashlib.sha256((here/'SequenceSourceEq.lean').read_bytes()).hexdigest()
assert strict['direct']=={'RehomeSequenceAdmission':modules['RehomeSequenceAdmission']['artifact']}
assert strict['owned']==17 and set(strict['axioms'])=={'propext','Quot.sound','Classical.choice'}
assert sum(costs['reference_checks'].values())==213
print(len(modules), 'project modules;', sum(r['owned'] for r in owned.values())+strict['owned'], 'owned declarations;', '29 command cases')
