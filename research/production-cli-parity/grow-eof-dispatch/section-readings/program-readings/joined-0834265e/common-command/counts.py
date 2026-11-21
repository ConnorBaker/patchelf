"""Count the checked command clients using traceable direct compiler bindings."""
import gzip,json
from pathlib import Path
root=Path(__file__).resolve().parent
rows=json.loads(gzip.decompress((root/'bindings.json.gz').read_bytes()))
def counts(names):
    seen=set()
    def visit(name):
        if name not in seen:
            seen.add(name)
            for dep in rows[name]['direct']:visit(dep)
    for name in names:visit(name)
    return dict(modules=len(seen),physical=sum(rows[k]['physical'] for k in seen),
                nonblank=sum(rows[k]['nonblank'] for k in seen),
                imports=sum(len(rows[k]['direct']) for k in seen))
sets={'MIPS':['GroupMain'],'i386':['Standalone'],'twoEndpoints':['GroupMain','Standalone'],
      'singleClient':['PackageCommands'],'fullLibraryAndEndpoints':['GroupMain','Standalone','Patchelf'],
      'fullLibraryAndClient':['PackageCommands','Patchelf']}
result={k:counts(ns) for k,ns in sets.items()}
assert result['fullLibraryAndClient']==counts(list(rows))
print(json.dumps(result,indent=2))
