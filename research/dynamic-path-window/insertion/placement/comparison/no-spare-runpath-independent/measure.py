"""Verify exact project bindings and compare frozen public, API and diagnostic source cones."""
import argparse, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser()
for n in ('build','previous','out'): p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args()
read=lambda f:json.loads(f.read_text())
digest=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sources=read(a.build/'parent-sources.json');arts=read(a.build/'parent-artifacts.json')
old=read(a.previous)['sources']
assert len(sources)==398 and len(old)==313
for n,r in sources.items():
    assert digest(Path(r['source']))==r['sha256']
    assert digest(a.build/'imports'/(n+'.olean'))==arts[n]
for n,r in old.items(): assert sources[n]['sha256']==r['source_sha256']
def cone(roots):
    live=set();todo=list(roots)
    while todo:
        n=todo.pop()
        if n in live: continue
        live.add(n);todo.extend(t for t in sources[n]['imports'] if t in sources)
    return live
def sumcost(ns):
    ll=[Path(sources[n]['source']).read_text().splitlines() for n in ns]
    return {'modules':len(ns),'physical':sum(map(len,ll)),'nonblank':sum(bool(l.strip()) for s in ll for l in s)}
records={}
ordered=sorted([r for f in a.build.glob('*-*/record.json') if (r:=read(f))['status']=='pass'],key=lambda r:r['utc'])
public=['RehomeReferences','RehomeElectionFacts','RehomeSymbolNames','RehomeSymbolSelection','RehomeReadMain','RehomeChoice','RehomeChoiceMain']
extra=['AutomaticDomain','ObservedRoundTrip']
assert len(ordered)==len(public)+len(extra)
baseline=dict(arts)
for r in ordered:
    f=Path(r['snapshot']);n=f.stem; imports=[t for l in f.read_text().splitlines() if l.startswith('import ') for t in l.split()[1:]]
    assert n in public+extra and n not in arts and all(t in sources for t in imports)
    assert r['source_sha256']==digest(f) and r['artifact_sha256']==digest(a.build/'imports'/(n+'.olean'))
    deps=cone(imports); recorded=r['imports']
    assert set(baseline)<=set(recorded)
    assert deps<=set(recorded) and all(arts[t]==val for t,val in recorded.items())
    assert r['compile_warning_free'] and r['audit_exit']==0 and set(r['axioms'])<={'Quot.sound','propext','Classical.choice'}
    records[n]=dict(source_sha256=r['source_sha256'],artifact_sha256=r['artifact_sha256'],direct=imports,
                    dependencies=len(deps),available=len(recorded),owned=r['owned_declarations'],axioms=r['axioms'])
    sources[n]=dict(source=str(f),imports=imports,sha256=r['source_sha256']);arts[n]=r['artifact_sha256']
groups=[['SymbolRunpathMain'],['RehomeChoice'],['RehomeChoiceMain'],['RehomeReadMain','RehomeChoiceMain'],
        ['RehomeChoiceMain','SymbolRunpathMain'],['RehomeChoiceMain','SymbolRunpathMain','TypedRunInsertion','UsefulWitnessMain'],
        ['SymbolRunpathMain','TypedRunInsertion','UsefulWitnessMain'],['SymbolRunpathMain','QualifyInsertion'],
        ['RehomeChoiceMain','RehomeReadMain','ObservedRoundTrip','AutomaticDomain']]
cost={'+'.join(g):sumcost(cone(g)) for g in groups}
def sums(names):return {k:sum(records[n][k] for n in names) for k in ['owned','available','dependencies']}
reports={'parent':398,'prior_313_sources_identical':313,'prior_313_artifacts_identical':sum(baseline[n]==r['artifact_sha256'] for n,r in old.items()),
         'primary_and_diagnostic':sums(public),'independent_theorems':sums(extra),'sources':records}
for file,value in [('cost.json',cost),('verification.json',reports)]:
    (a.out/file).write_text(json.dumps(value,indent=2)+'\n')
print(json.dumps([reports['primary_and_diagnostic'],reports['independent_theorems'],reports['prior_313_artifacts_identical'],cost]))
