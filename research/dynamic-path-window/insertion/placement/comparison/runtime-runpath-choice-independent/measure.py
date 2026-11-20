"""Check the two fresh compiler records against their full source-consistent parent."""
import argparse, hashlib, json
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['parent','build','out']:
    p.add_argument('--'+n,type=Path,required=True)
a=p.parse_args()
def read(path): return json.loads(path.read_text())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def write(name,x): (a.out/name).write_text(json.dumps(x,indent=2)+'\n')
selection=a.parent/'selection.json'; artifacts=a.parent/'all-artifacts.json'
assert sha(selection)=='bbeef0c68a5f470d591e6e1818e1d240f316d759799eba57021e4fcf897d9a6d'
assert sha(artifacts)=='1cc5186f519a9ca5f9fb25464905757325dc6e0df64f940aad278673d8e0c63b'
catalogue=read(selection); known=read(artifacts)
assert set(catalogue)==set(known)
for name,entry in catalogue.items():
    assert sha(Path(entry['source']))==entry['sha256']
    assert sha(a.parent/'imports'/(name+'.olean'))==known[name]
def cone(roots):
    found=set()
    def visit(n):
        if n in found: return
        found.add(n)
        for dep in catalogue[n]['imports']:
            if dep in catalogue: visit(dep)
    for n in roots: visit(n)
    return found
records={}
for n in ['RunpathChoice','RunpathChoiceMain']:
    matches=list(a.build.glob(n+'-*/record.json'))
    r,=[r for f in matches if (r:=read(f))['status']=='pass']
    source=Path(r['snapshot']);assert sha(source)==r['source_sha256']
    imports=[m for l in source.read_text().splitlines() if l.startswith('import ') for m in l.split()[1:]]
    assert all(i in catalogue for i in imports)
    deps=cone(imports)
    assert known==r['imports']
    assert all(known[i]==r['imports'][i] for i in deps)
    assert sha(a.build/'imports'/(n+'.olean'))==r['artifact_sha256']
    records[n]=dict(source_sha256=sha(source),artifact_sha256=r['artifact_sha256'],direct=imports,
                    available=len(known),actual_transitive=len(deps),owned=r['owned_declarations'],axioms=r['axioms'],
                    binding_map_sha256=hashlib.sha256(json.dumps(r['imports'],sort_keys=True).encode()).hexdigest(),
                    audit_sha256=sha(Path(r['snapshot']).with_name('audit.log')),
                    compile_log_empty=Path(r['snapshot']).with_name('compile.log').stat().st_size==0)
    catalogue[n]=dict(source=str(source),sha256=sha(source),imports=imports)
    known[n]=r['artifact_sha256']
write('verification.json',dict(verified_parent_sources=387,selection_sha256=sha(selection),artifact_map_sha256=sha(artifacts),fresh=records))
groups=[['PoolSlotEffect'],['SingleSourceNewText'],['RunpathChoice'],['PoolSlotEffect','SingleSourceNewText'],
        ['PoolSlotMain'],['SingleSourceMain'],['PoolSlotMain','SingleSourceMain'],['RunpathChoiceMain'],
        ['PoolSlotMain','SingleSourceMain','RunpathChoiceMain'],['SingleSourceRetainedMain','PoolSlotMain','SingleSourceMain','RunpathChoiceMain']]
cost={}
for roots in groups:
    names=cone(roots)
    sources=[Path(catalogue[n]['source']).read_text().splitlines() for n in names]
    cost['+'.join(roots)]=dict(modules=len(names),physical=sum(map(len,sources)),nonblank=sum(bool(l.strip()) for s in sources for l in s))
write('cost.json',cost)
