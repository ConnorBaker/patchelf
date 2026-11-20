"""Compare the original compilation bindings, kernel inventories and actual emitted C."""
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from functools import cache
from pathlib import Path

stage = Path(sys.argv[1]).resolve()
old, new = stage/'parent', stage/'repo/lean'
base, tip = '62f0da282372962b18095adc438382505736a81f', 'ad5709eb00625ea708d7bff21acf084006f9d54e'
rev = set(json.loads((stage/'affected.json').read_text())['lean'])
def git(*args):
    return subprocess.check_output(['git', '-C',new.parent,*args])
@cache
def sha(p):
    with p.open('rb') as stream: return hashlib.file_digest(stream,'sha256').hexdigest()
def inventory(root):
    return {s['name']:s['importArts'] for p in (root/'.lake/build/ir').rglob('*.setup.json')
            if (s:=json.loads(p.read_text()))['name'].startswith('Patchelf')}
files=git('ls-tree','-r','--name-only',tip,'lean').decode().splitlines()
inputs=[n for n in files if n.endswith(('.lean','.c')) or n in ('lean/lean-toolchain','lean/lake-manifest.json')]
a,b=map(inventory,(old,new)); assert a.keys()==b.keys()
found=re.findall(r'Built (Patchelf(?:\.\w+)*) \(', (stage/'reverse-build.log').read_text())
assert rev<=set(found) and rev=={n for n,v in b.items() if 'Patchelf.Elf.ByteLevel' in (set(v)|{n})}
rows={}
for root,commit,mods in ((old,base,a),(new,tip,b)):
    sizes=Counter(); counts=Counter(); bindings=[]
    for name in inputs:
        data=(root/name[5:]).read_bytes(); assert data==git('show',commit+':'+name)
        if name.endswith('.lean'):
            sizes.update(files=1,physical=len(data.splitlines()),nonblank=sum(bool(x.strip()) for x in data.splitlines()))
    for mod,v in sorted(mods.items()):
        for dep,paths in sorted(v.items()):
            for p in map(Path,paths):
                cli=dep.startswith('Cli.')
                d=root/('.lake/packages/Cli/.lake/build/lib/lean' if cli else '.lake/build/lib/lean')
                here=d.joinpath(*dep.split('.')[:-1],p.name)
                h=sha(here); assert sha(p)==h, (mod,dep)
                if root==new:
                    if mod in rev: assert p==here
                    else: assert dep not in rev and str(p) in a[mod][dep]
                counts['Cli' if cli else 'project']+=1
                bindings.append([mod,dep,p.name,h])
    elf=root/'.lake/build/bin/patchelf'
    rows[commit]=dict(inputs=len(inputs),wholeTrackedLean=sizes,modules=len(mods),bindings=counts,
                      sortedBindingsSha256=hashlib.sha256(json.dumps(bindings,sort_keys=True).encode()).hexdigest(),
                      executableSha=sha(elf),executableBytes=elf.stat().st_size)
def decls(label):
    return {r['name']:r for r in json.loads((stage/(label+'-audit/exports.json')).read_text())}
x,y=map(decls,('old','new'))
public={n for n,r in x.items() if not r['private']}; assert public<=y.keys()
literal={n for n in public if x[n]['levels']==y[n]['levels'] and x[n]['type']==y[n]['type']}
changed=public-literal
assert len(changed)==14 and all(re.fullmatch(r'Patchelf.Elf.readU(16|32|64)_byte_\d+',n) for n in changed)
assert (stage/'old-types2.log').read_bytes()==b''
assert all(x[n]['value']==y[n]['value'] for n in public)
standard={'propext','Quot.sound','Classical.choice'}
def extra(ds): return sorted({a for r in ds.values() for a in r['axioms']}-standard)
assert len(extra(x))==14 and not extra(y)
cg={}
for p in (old/'.lake/build/ir').rglob('*.c'):
    rel=p.relative_to(old); dst=new/rel
    if sha(p)!=sha(dst): cg[str(rel)]=[p.stat().st_size,dst.stat().st_size]
assert list(cg)==['.lake/build/ir/Patchelf/Elf/ByteLevel.c']
print(json.dumps(dict(production=rows,reverse=sorted(rev),publicOldTypes=len(public),
  literalTypes=len(literal),kernelAcceptedPreviousTypes=sorted(changed),
  publicDefinitionsWithIdenticalBodies=sum(x[n]['kind']=='definition' for n in public),
  owned=[len(x),len(y)],nonstandard=[extra(x),extra(y)],changedGeneratedC=cg),indent=2))
