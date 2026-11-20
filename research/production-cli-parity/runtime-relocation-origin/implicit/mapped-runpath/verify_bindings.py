"""Validate the original source-fresh parent, a full source-reverse rebuild, and retained bindings."""
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys

parent, target, buildlog = [Path(p).resolve() for p in sys.argv[1:4]]
parent_pin,target_pin,expected,jobs=sys.argv[4:8]
seeds_wanted=set(expected.split(','))
jobs=int(jobs)
git=lambda p,*opts:subprocess.check_output(['git','-C',p,*opts])
cache={}
def digest(p):
    if p not in cache:
        cache[p]=sha256(p.read_bytes()).hexdigest()
    return cache[p]
def source_snapshot(p, pin):
    assert git(p,'rev-parse','HEAD').decode().strip()==pin
    names=git(p,'ls-tree','-r','--name-only',pin,'--','../lean').decode().splitlines()
    names=[n.removeprefix('lean/') for n in names if n.endswith(('.lean','.c','lean-toolchain','lake-manifest.json'))]
    for n in names:
        assert (p/n).read_bytes()==git(p,'show',pin+':lean/'+n)
    return {n:digest(p/n) for n in names}
pa,ta=source_snapshot(parent,parent_pin),source_snapshot(target,target_pin)
assert pa.keys() <= ta.keys()
seeds={n.removesuffix('.lean').replace('/','.') for n in ta if pa.get(n)!=ta[n]}
assert seeds==seeds_wanted
def setups(root):
    refs=[json.loads(f.read_text()) for f in (root/'.lake/build/ir').rglob('*.setup.json')]
    return {s['name']:s for s in refs}
old,new=setups(parent),setups(target)
assert old.keys() <= new.keys()
reverse={m for m,setup in new.items() if m in seeds or set(setup["importArts"]) & seeds or (m in old and set(old[m]["importArts"]) & seeds)}
def module_path(root, name, artifact):
    directory='.lake/packages/Cli/.lake/build/lib/lean' if name.startswith('Cli.') else '.lake/build/lib/lean'
    return root/directory/Path(*name.split('.')[:-1])/artifact.name
pairs=lambda setup:sorted((dep,Path(path)) for dep,paths in setup['importArts'].items() for path in paths)
log=buildlog.read_text()
assert f'Build completed successfully ({jobs} jobs)' in log
bindings=[]
for m in sorted(new):
    if m in reverse:
        assert 'Built '+m+' (' in log,(m,'not rebuilt')
        original,targetroot=new[m],target
    else:
        assert set(old[m]['importArts'])==set(new[m]['importArts'])
        assert not set(old[m]['importArts'])&reverse
        original,targetroot=old[m],parent
        p=Path(*m.split('.'))
        for artifact in (parent/'.lake/build/lib/lean'/p.parent).glob(p.name+'.*'):
            if artifact.is_file() and not artifact.name.endswith(('.hash','.trace')):
                assert digest(artifact)==digest(target/artifact.relative_to(parent)),artifact
    for dep,original_path in pairs(original):
        if m in reverse:
            assert original_path==module_path(targetroot,dep,original_path)
        else:
            assert digest(original_path)==digest(module_path(parent,dep,original_path))
        elected=module_path(target,dep,original_path)
        assert digest(original_path)==digest(elected)
        bindings.append([m,dep,original_path.name,digest(elected)])
print(json.dumps(dict(parent=parent_pin,source=target_pin,inputs=len(ta),modules=len(new),
                      rebuilt=sorted(reverse),reused=len(new)-len(reverse),bindings=len(bindings),
                      bindingDigest=sha256(json.dumps(bindings,sort_keys=True).encode()).hexdigest(),
                      executable=digest(target/'.lake/build/bin/patchelf')),indent=2))
