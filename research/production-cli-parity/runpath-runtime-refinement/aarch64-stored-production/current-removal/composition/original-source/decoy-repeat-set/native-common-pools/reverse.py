"""Remove the compiler and native facets for the four seeds and all transitive Main users, in a private cache."""
import argparse,json
from pathlib import Path
arg=argparse.ArgumentParser()
for k in ('parent','target','out'):arg.add_argument('--'+k,type=Path,required=True)
a=arg.parse_args()
assert a.parent.resolve()!=a.target.resolve() and not a.out.exists()
seeds={'Patchelf.Elf.'+s for s in ['ClassPathSlot','StoredRunpathStop','StoredRunpathRemoval','StoredRunpathReader']}
def imports(n):
    return json.loads((a.parent/'.lake/build/ir'/('/'.join(n.split('.'))+'.setup.json')).read_text())['importArts']
top='Patchelf.Main'; mods={n for n in imports(top) if n.startswith('Patchelf.')}|{top}
rev=sorted({n for n in mods if seeds.intersection(imports(n))}|seeds)
dropped=[]
for n in rev:
    path=Path(*n.split('.'))
    for area in ['ir','lib/lean']:
        q=a.target/'.lake/build'/area/path
        for f in q.parent.glob(q.name+'.*'):
            if f.is_file():
                f.unlink();dropped.append(str(f.relative_to(a.target)))
for f in (a.target/'.lake/build/bin').glob('patchelf*'):
    if f.is_file():f.unlink();dropped.append(str(f.relative_to(a.target)))
a.out.write_text(json.dumps(dict(modules=sorted(mods),reverse=rev,dropped=dropped),indent=2)+'\n')
