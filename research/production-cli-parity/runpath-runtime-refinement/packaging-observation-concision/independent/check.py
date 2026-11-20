"""Verify the fixed graph, whole-source costs, recorded proof and actual compilation bindings."""
from functools import cache
import gzip,hashlib,json
from pathlib import Path
p=Path(__file__).parent
def load(f):
 data=f.read_bytes();return json.loads(gzip.decompress(data) if f.suffix=='.gz' else data)
m=load(p/'final-sources.json.gz')
r=load(p/'review.json')
parent=load(p.parent.parent/'bounded-gnu-packaging/normal-sources.json.gz')
fresh=load(p/'fresh-bindings.json.gz')
axes=load(p/'owned.json.gz')
@cache
def deps(n):return {n}.union(*(deps(k) for k in m[n]['deps']))
oldf=lambda v:hashlib.sha256(v.read_bytes()).hexdigest()
assert oldf(p/'final-sources.json.gz')==r['new_manifest']
assert set(axes)==set(m)|set(r['proofs'])
assert len(m)==r['whole_catalogue']['modules'] and sum(v['physical'] for v in m.values())==r['whole_catalogue']['physical']
assert all(set(v['axioms'])<={'propext','Quot.sound','Classical.choice'} and v['owned']>0 for v in axes.values())
assert {n for n,v in m.items() if v['origin']=='fresh'}==fresh.keys()
inversions=load(p/'ancestry-inversions.json')
assert set(inversions['dirty'])==set(fresh)
assert set(fresh)=={n for n in m if set(inversions['roots'])&deps(n)}
for n,v in fresh.items():
 assert v['source']==m[n]['source'] and v['artifact']==m[n]['artifact']
 assert v['bindings']=={k:m[k]['artifact'] for k in deps(n)-{n}}
for n,v in m.items():
 if v['origin']=='baseline':
  assert all(m[k]['source']==parent[k]['source'] and m[k]['artifact']==parent[k]['artifact'] and set(m[k]['deps'])==set(parent[k]['deps']) for k in deps(n))
for n,v in r['selection_costs'].items():
 assert len(deps(n))==v['new']['modules'] and sum(m[k]['physical'] for k in deps(n))==v['new']['physical']
assert sum(len(v['bindings']) for v in fresh.values())==r['fresh_bindings']
assert all(oldf(p.parent/(n+'.lean'))==v['source'] for n,v in r['proofs'].items())
print('Checked',len(m),'modules,',len(fresh),'fresh bindings records,',r['fresh_bindings'],'verified transitive bindings')
