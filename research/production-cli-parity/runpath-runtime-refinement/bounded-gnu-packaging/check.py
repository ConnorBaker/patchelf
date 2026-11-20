"""Check source ancestry and all recorded compiler bindings against the pinned parent."""
from functools import cache
import gzip
import hashlib
import json
from pathlib import Path
import argparse

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo',type=Path,required=True)
args=parser.parse_args()
here=Path(__file__).resolve().parent
def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))
g=load(here/'sources.json.gz')
rr=load(here/'bindings.json.gz')
base=load(args.repo/'research/production-cli-parity/runpath-runtime-refinement/packaging-optional-role/sources.json.gz')
v=json.loads((here/'verification.json').read_text())
@cache
def deps(n):
    return {n}.union(*(deps(k) for k in g[n]['deps']))
delta=set(v['source_changes'])
assert set(g)==set(base)|{"GNUPrefixMapping"} and len(base)==415
assert {n for n in g if n not in base or g[n]['source']!=base[n]['source']}==delta
assert {n for n in g if deps(n)&delta}==set(rr)
assert hashlib.sha256((here/'sources.json.gz').read_bytes()).hexdigest()==v['source_manifest_sha256']
for n,row in g.items():
    if n in base:
        assert row['parent_artifact']==base[n]['artifact'] and row['parent_source']==base[n]['source']
        if n!='RetainedHashReadback':
            assert set(row['deps'])==set(base[n]['deps'])
        else:
            assert set(row['deps'])==set(base[n]['deps'])|{'GNUPrefixMapping'}
    if n not in rr:
        assert row['artifact']==base[n]['artifact'] and row['source']==base[n]['source']
    else:
        assert set(rr[n]['axioms'])<={'propext','Quot.sound','Classical.choice'}
        assert rr[n]['bindings']=={d:g[d]['artifact'] for d in deps(n)-{n}}
assert sum(len(rec['bindings']) for rec in rr.values())==v['bindings']
assert sum(rec['owned'] for rec in rr.values())==v['owned']
print(f"{len(g)} modules, {len(rr)} recompiled, {v['bindings']} transitive bindings")

normal_path=here/'default-selection.json'
if normal_path.exists():
    normal=json.loads(normal_path.read_text())
    nr=load(here/'default-bindings.json.gz')
    overlay=load(here/'default-changes.json.gz')
    assert hashlib.sha256((here/'sources.json.gz').read_bytes()).hexdigest()==normal['parent']
    assert {n for n in g if deps(n)&overlay.keys()}==set(nr)
    for n,r in nr.items():
        assert set(r['direct'])==set(g[n]['deps'])
        assert r['bindings']=={d:nr.get(d,g[d])['artifact'] for d in deps(n)-{n}}
        assert set(r['axioms'])<={'propext','Quot.sound','Classical.choice'}
        expected=hashlib.sha256(overlay[n].encode()).hexdigest() if n in overlay else g[n]['source']
        assert expected==r['source']
    assert sum(r['owned'] for r in nr.values())==normal['owned']
    assert sum(len(r['bindings']) for r in nr.values())==normal['actual_bindings']
    print(f"{len(nr)} recompiled for four-argument default, {normal['actual_bindings']} transitive bindings")
