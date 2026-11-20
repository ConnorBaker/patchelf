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
base=load(args.repo/'research/production-cli-parity/runpath-runtime-refinement/ordinary-source-rehome/sources.json.gz')
v=json.loads((here/'verification.json').read_text())
@cache
def deps(n):
    return {n}.union(*(deps(k) for k in g[n]['deps']))
delta=set(v['source_changes'])
assert set(g)==set(base) and len(g)==405
assert {n for n in g if g[n]['source']!=base[n]['source']}==delta
assert {n for n in g if deps(n)&delta}==set(rr)
assert hashlib.sha256((here/'sources.json.gz').read_bytes()).hexdigest()==v['source_manifest_sha256']
for n,row in g.items():
    assert row['parent_artifact']==base[n]['artifact'] and row['parent_source']==base[n]['source']
    assert set(row['deps'])==set(base[n]['deps'])
    if n not in rr:
        assert row['artifact']==base[n]['artifact'] and row['source']==base[n]['source']
    else:
        assert set(rr[n]['axioms'])<={'propext','Quot.sound','Classical.choice'}
        assert rr[n]['bindings']=={d:g[d]['artifact'] for d in deps(n)-{n}}
assert sum(len(rec['bindings']) for rec in rr.values())==v['bindings']
assert sum(rec['owned'] for rec in rr.values())==v['owned']
print(f"{len(g)} modules, {len(rr)} recompiled, {v['bindings']} transitive bindings")
