"""Bind the private native CLI cache to actual sources, compiler imports, and linked objects."""
import argparse, gzip, hashlib, json, shlex, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('parent','target','reverse','parent-receipt','out'):p.add_argument('--'+k,type=lambda x:Path(x).resolve(),required=True)
a=p.parse_args();r=json.loads(a.reverse.read_text()); before=a.parent; after=a.target; b=after/'.lake/build'
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def git(q,*opts):return subprocess.check_output(['git','-C',str(q),*opts])
def rooted(q,rel):
    f=q/rel; assert git(q,'show','HEAD:lean/'+str(rel))==f.read_bytes();return sha(f)
assert git(before,'rev-parse','HEAD').decode().strip().startswith('9796eb3d')
mods=set(r['modules']);fresh=set(r['reverse'])
archived=json.loads(gzip.decompress(Path(__file__).with_name("inherited-imports.json.gz").read_bytes()))
audit={};bind=[];facets=[]; links=[]; changed=[]
def absfac(q,n):
    mod=Path(*n.split('.')); root=q/'.lake/build'
    return [root/dir/(str(mod)+ext) for dir,ext in [
      ('lib/lean','.olean'),('lib/lean','.olean.private'),('lib/lean','.olean.server'),('lib/lean','.ilean'),('lib/lean','.ir'),
      ('ir','.c'),('ir','.c.o.export')]]
for n in sorted(mods):
    rel=Path(*n.split('.')).with_suffix('.lean')
    if rooted(before,rel)!=rooted(after,rel):changed.append(n)
    other,fs=absfac(before,n),absfac(after,n)
    for f,old in zip(fs,other):
        assert f.exists()==old.exists(), (n,f)
        if not f.is_file():continue
        if n not in fresh:assert sha(f)==sha(old)
        else:assert f.stat().st_mtime_ns >= a.reverse.stat().st_mtime_ns,(n,f)
        facets.append((n,str(f.relative_to(b)),sha(f)))
    mod=Path(*n.split('.'))
    setup_rel=Path('.lake/build/ir')/(str(mod)+'.setup.json')
    setup=after/setup_rel
    if n not in fresh:assert sha(setup)==sha(before/setup_rel)
    arts=json.loads(setup.read_text())['importArts']
    for imp,files in arts.items():
        for raw in files:
            orig=Path(raw)
            owner=after if imp.startswith('Patchelf.') else after/'.lake/packages/Cli'
            f=owner/'.lake/build/lib/lean'/Path(*imp.split('.')[:-1])/orig.name
            if n in fresh:
                assert orig.resolve()==f.resolve() and orig.is_file(),(n,raw)
            else:
                expected=archived[imp+':'+orig.name]
                assert sha(f)==expected,(n,raw)
                if orig.exists():assert sha(orig)==expected,(n,raw)
            bind.append((n,imp,orig.name,sha(f)))
    audit[n]={'source':sha(after/rel),'importBindings':sum(map(len,arts.values()))}
trace=json.loads((b/'bin/patchelf.trace').read_text())
cmd=shlex.split(trace['log'][0]['message'].removeprefix('.> '))
for token in cmd:
    if token.endswith(('.c.o.export','.a')):
        q=Path(token)
        assert q.is_absolute() and q.is_file()
        if str(q).startswith(str(after)):links.append((str(q.relative_to(after)),sha(q)))
        else:links.append((q.name,sha(q)))
products={rel for rel,h in links}
for n in mods:
    assert str(absfac(after,n)[-1].relative_to(after)) in products,n
assert '.lake/build/lib/libpatchelf_posix.a' in products
assert sha(before/'.lake/build/lib/libpatchelf_posix.a')==sha(after/'.lake/build/lib/libpatchelf_posix.a')
assert (after/'../version').read_bytes()==git(after,'show','HEAD:version')
rawhash=lambda xs:hashlib.sha256(json.dumps(xs,separators=(',',':')).encode()).hexdigest()
summary={'old':git(before,'rev-parse','HEAD').decode().strip(),'current':git(after,'rev-parse','HEAD').decode().strip(),
 'parentBindings':sha(a.parent_receipt),'parentExecutable':sha(before/'.lake/build/bin/patchelf'),'executable':sha(b/'bin/patchelf'),
 'seeds':sorted(changed),'compiled':sorted(fresh),'inherited':len(mods-fresh),'modules':len(mods),'deletedFacets':len(r['dropped']),
 'facets':len(facets),'facetDigest':rawhash(facets),'bindings':len(bind),'bindingDigest':rawhash(bind),'linkInputs':links,
 'sources':audit,'support':{str(q):rooted(after,q) for q in map(Path,['ffi/posix.c','lakefile.lean','lake-manifest.json','lean-toolchain'])}}
a.out.write_text(json.dumps(summary,indent=2)+'\n')
