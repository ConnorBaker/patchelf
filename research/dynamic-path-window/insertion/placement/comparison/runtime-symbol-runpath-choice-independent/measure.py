"""Check each direct and transitive project binding in compilation order; count source unions."""
import argparse, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('build','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
read=lambda x:json.loads(x.read_text())
sha=lambda b:hashlib.sha256(b).hexdigest()
selection=read(a.build/'parent-sources.json'); artifacts=read(a.build/'parent-artifacts.json')
assert len(selection)==len(artifacts)==389
removed={'RunpathChoice','RunpathChoiceMain'}
for n,v in selection.items():
    assert sha(Path(v['source']).read_bytes())==v['sha256']
    if n not in removed:
        assert all(i not in removed for i in v['imports'])
        assert sha((a.build/'imports'/(n+'.olean')).read_bytes())==artifacts[n]
for n in removed:
    del artifacts[n];del selection[n]
def cone(roots):
    stack=list(roots); acc=set()
    while stack:
        n=stack.pop()
        if n in acc: continue
        acc.add(n)
        stack.extend(x for x in selection[n]['imports'] if x in selection)
    return acc
records={}
entries=sorted([read(path) for path in a.build.glob('*-*/record.json') if read(path)['status']=='pass'],key=lambda r:r['utc'])
for r in entries:
    src=Path(r['snapshot']);n=src.stem; assert n not in artifacts
    iface=[word for line in src.read_text().splitlines() if line.startswith('import ') for word in line.split()[1:]]
    deps=cone([i for i in iface if i in selection])
    assert r['imports']==artifacts
    assert sha(src.read_bytes())==r['source_sha256']
    assert sha((a.build/'imports'/(n+'.olean')).read_bytes())==r['artifact_sha256']
    assert r['compile_warning_free'] and r['audit_exit']==0 and r['owned_declarations']>0
    assert set(r['axioms'])<={'propext','Quot.sound','Classical.choice'}
    selection[n]=dict(source=str(src),sha256=r['source_sha256'],imports=iface)
    artifacts[n]=r['artifact_sha256']
    records[n]=dict(source_sha256=r['source_sha256'],artifact_sha256=r['artifact_sha256'],available=len(r['imports']),
                    transitive=len(deps),owned=r['owned_declarations'],direct=iface,
                    axioms=r['axioms'],audit_log_sha256=sha(src.with_name('audit.log').read_bytes()))
cost={}
groups=[['RunpathChoiceMain'],['SymbolChoiceStages'],['SymbolRunpathMain'],['RunpathChoiceMain','SymbolRunpathMain'],
        ['SingleSourceRetainedMain','PoolSlotMain','SingleSourceMain','RunpathChoiceMain'],
        ['SingleSourceRetainedMain','PoolSlotMain','SingleSourceMain','RunpathChoiceMain','SymbolRunpathMain']]
for roots in groups:
    names=cone(roots);sources=[Path(selection[n]['source']).read_text().splitlines() for n in names]
    cost['+'.join(roots)]=dict(modules=len(names),physical=sum(len(s) for s in sources),nonblank=sum(bool(l.strip()) for s in sources for l in s))
def write(n,o): (a.out/n).write_text(json.dumps(o,indent=2)+'\n')
final=cone(['SymbolRunpathMain'])
assert set(records)-{'RunpathChoiceMain'}<=final
write('verification.json',dict(parent=389,reverse_rebuilt=sorted(removed),records=records,
       available=sum(r['available'] for r in records.values()),transitive=sum(r['transitive'] for r in records.values()),
       owned=sum(r['owned'] for r in records.values())))
write('cost.json',cost)
