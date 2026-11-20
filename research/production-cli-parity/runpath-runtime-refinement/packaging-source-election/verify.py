"""Check the recorded source ancestry, comparison sources, and paired command observations."""
from functools import cache
import gzip
import hashlib
import json
from pathlib import Path

here=Path(__file__).resolve().parent
prior=here.parent/'packaging-observation-concision'
def read(path):
    data=path.read_bytes()
    return json.loads(gzip.decompress(data) if path.suffix=='.gz' else data)
def sha(data):
    return hashlib.sha256(data).hexdigest()
r=read(here/'source-bindings.json.gz')
modules=r['modules']
basefile=prior/'independent/final-sources.json.gz'
base=read(basefile)
edits=read(here/'edits.json')
assert sha(basefile.read_bytes())==r['parent_source_index_sha256']
assert set(modules)==set(base)
@cache
def cone(n):
    return {n}.union(*(cone(x) for x in modules[n]['direct']))
fresh=0
for n,rec in modules.items():
    assert rec['src']==(edits[n]['after'] if n in edits else base[n]['source'])
    assert sorted(rec['direct'])==sorted(base[n]['deps'])
    assert all(b==[modules[x]['artifact'],modules[x]['token']] for x,b in rec['direct'].items())
    assert rec['token']==sha(json.dumps([r['parent_bound_sha256'],rec['src'],rec['direct']],sort_keys=True).encode())
    if cone(n)&edits.keys():
        fresh+=1
        assert rec['route']=='compile'
        assert all(rec['start']>=modules[x]['end'] for x in cone(n)-{n} if 'end' in modules[x])
    else:
        assert rec['route']=='parent' and rec['artifact']==base[n]['artifact']
assert fresh==97 and len(modules)==420
executions=read(here/'executions.json.gz')
assert executions['ordinary']==read(prior/'ordinary.json.gz')
assert executions['bounded_gnu']==read(prior/'acquisition.json')
assert executions['dual_faults']==read(here/'error-order.json')
assert len(executions['dual_faults'])==6
assert all(r['destinations_retained'] for r in executions['dual_faults'])
audit=read(here/'axioms.json.gz')
owned=audit['owned']
assert set(owned)==set(modules)|set(audit['comparisons'])
assert all(r['count']>0 and set(r['axioms'])<={'propext','Quot.sound','Classical.choice'} for r in owned.values())
for n,rec in audit['comparisons'].items():
    f=(here if n=='SourceElectionEq' else prior)/(n+'.lean')
    assert sha(f.read_bytes())==rec['source']
assert len(read(here/'branch-consumers.json.gz')['hits'])==0
print(f"{len(modules)} modules, {fresh} compiled, {sum(len(cone(n))-1 for n in modules if modules[n]['route']=='compile')} rebuilt transitive edges, {sum(v['count'] for v in owned.values())} audited declarations, 35 command cases")
