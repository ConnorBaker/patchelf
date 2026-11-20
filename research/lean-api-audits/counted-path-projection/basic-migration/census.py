from pathlib import Path
from hashlib import sha256
from functools import cache
import json, re, sys
old,new=map(Path,sys.argv[1:3])
@cache
def digest(p): return sha256(p.read_bytes()).hexdigest()
lib=Path('.lake/build/lib/lean')
files=sorted((old/lib).rglob('*.olean')); changed=[]; unchanged_claim=[]; bad=[]; generated=[]
bindings=0; counts={}; reverse=[]
changed_names={'.'.join(f.relative_to(old/lib).with_suffix('').parts) for f in files if digest(old/f.relative_to(old/lib).with_suffix('.lean')) != digest(new/f.relative_to(old/lib).with_suffix('.lean'))}
rebuilt=set(re.findall(r'Built (Patchelf(?:[.]\w+)*) \(',Path(sys.argv[3]).read_text()))
for f in files:
    rel=f.relative_to(old/lib)
    mod='.'.join(rel.with_suffix('').parts)
    src=rel.with_suffix('.lean')
    s0,s1=old/src,new/src
    if digest(s0)!=digest(s1): changed.append(mod)
    setup=Path('.lake/build/ir')/rel.with_suffix('.setup.json')
    args=json.loads((new/setup).read_text())['importArts']
    for name,paths in args.items():
        for path in paths:
            p=Path(path)
            if name.startswith('Patchelf'):
                selected=new/lib/p.relative_to(str(p).split('/.lake/build/lib/lean/')[0]+'/.lake/build/lib/lean')
            elif name.startswith('Cli'): 
                selected=new/'.lake/packages/Cli'/lib/p.relative_to(str(p).split('/.lake/build/lib/lean/')[0]+'/.lake/build/lib/lean')
            else: continue
            bindings+=1
            if not p.is_file() or not selected.is_file() or digest(p)!=digest(selected): bad.append([mod,path,str(selected)])
    code=Path('.lake/build/ir')/src.with_suffix('.c')
    if (new/code).exists() and (old/code).exists() and digest(new/code)!=digest(old/code): generated.append(mod)
    for suffix in ['.olean','.ir','.olean.server','.olean.private']:
        one=(old/lib)/rel.with_suffix(suffix);two=(new/lib)/rel.with_suffix(suffix)
        if one.exists() and two.exists() and digest(one)!=digest(two): counts[suffix]=counts.get(suffix,0)+1
    if mod in changed_names or changed_names.intersection(args):
        reverse.append(mod)
        if mod not in rebuilt: unchanged_claim.append(mod)
print(json.dumps(dict(modules=len(files),changedSources=changed, sourceReverseWithoutBuild=unchanged_claim, sourceReverse=len(reverse),fresh=len(rebuilt), boundFacets=bindings, bad=bad, distinctFacetCounts=counts,changedGeneratedC=generated),indent=2))
