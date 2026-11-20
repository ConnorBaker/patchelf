"""Check native product against the pinned predecessor and the compiler input/setup on disk."""
import argparse,gzip,hashlib,json,shlex,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('previous','product','previous-bindings','native-receipt','out'):
    p.add_argument('--'+k,type=lambda x:Path(x).resolve(),required=True)
a=p.parse_args();old,new=a.previous,a.product
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def git(root,*args):return subprocess.check_output(['git','-C',root,*args])
assert git(old,'rev-parse','HEAD').decode().strip()=='4a467e7fd61ac6c7df87a3e1ff39b3d6fb9441c3'
assert git(new,'rev-parse','HEAD').decode().strip()=='8d249626d14930a1ebecb24fc5f202076a2e6d31'
prior=json.loads(a.previous_bindings.read_bytes())
receipt=json.loads(a.native_receipt.read_bytes())
assert sha(a.previous_bindings)==receipt['baseReceipt']
assert sha(old/'.lake/build/bin/patchelf')==prior['native']
def files(root):
    return {str(f.relative_to(root/'.lake/build/ir')).removesuffix('.setup.json'):f for f in (root/'.lake/build/ir').rglob('*.setup.json')}
def hexgit(root,rel):
    f=root/rel
    assert f.read_bytes()==git(root,'show','HEAD:lean/'+str(rel)),rel
    return sha(f)
memo={}
def h(f):
    key=f.resolve()
    if key not in memo:memo[key]=sha(f)
    return memo[key]
prior_setup=files(old); setup=files(new)
fresh={m.replace('.','/') for m in receipt['fresh']}
assert setup.keys()-prior_setup.keys()=={'Patchelf/Elf/StoredDynamicCapacity'}
assert not prior_setup.keys()-setup.keys()
nodes={};products=[];links=[]
for m,f in sorted(setup.items()):
    data=json.loads(f.read_bytes());src=Path(m+'.lean');source=hexgit(new,src)
    if m not in fresh:
        assert source==hexgit(old,src) and h(f)==h(prior_setup[m]),m
    fl={}
    for folder,suf in [('lib/lean','.olean'),('lib/lean','.olean.private'),('lib/lean','.olean.server'),('lib/lean','.ilean'),('lib/lean','.ir'),('ir','.c'),('ir','.c.o.export')]:
        sub=Path('.lake/build')/folder/(m+suf);target=new/sub;prev=old/sub
        if m not in fresh:
            assert target.exists()==prev.exists(),(m,suf)
            if target.exists():assert h(target)==h(prev),(m,suf)
        if target.is_file():fl[suf]=h(target);products.append((m,suf,fl[suf]))
    bindings=[]
    for name,paths in data['importArts'].items():
        parent=new/'.lake/packages/Cli' if name=='Cli' or name.startswith('Cli.') else new
        stem=name.replace('.','/')
        for raw in paths:
            ref=Path(raw);ext=ref.name[len(name.split('.')[-1]):]
            actual=parent/'.lake/build/lib/lean'/(stem+ext)
            if actual.is_file():
                assert h(ref)==h(actual),(m,name,raw)
                if m in fresh:assert ref.resolve()==actual.resolve(),(m,raw,actual)
                bindings.append([name,ext,h(actual)])
            else:
                assert not ref.exists() and m not in fresh,(m,name,raw)
                bindings.append([name,ext,None])
    nodes[m]=dict(source=source,setup=h(f),facets=fl,imports=bindings,state='fresh' if m in fresh else 'inherited')
trace=json.loads((new/'.lake/build/bin/patchelf.trace').read_bytes())['log'][0]['message']
for tok in shlex.split(trace.removeprefix('.> ')):
    if tok.endswith(('.c.o.export','.a')):
        f=Path(tok);assert f.is_file()
        links.append((str(f.relative_to(new)) if f.is_relative_to(new) else str(f.name),h(f)))
objects={x[0] for x in links}
old_cmd=shlex.split(json.loads((old/'.lake/build/bin/patchelf.trace').read_bytes())['log'][0]['message'].removeprefix('.> '))
def linked_modules(tokens,prefix):
    root=prefix/'.lake/build/ir'
    return {str(Path(x).relative_to(root)).removesuffix('.c.o.export') for x in tokens if x.endswith('.c.o.export') and Path(x).is_relative_to(root)}
linked=linked_modules(shlex.split(trace.removeprefix('.> ')),new)
assert linked == linked_modules(old_cmd,old)|{'Patchelf/Elf/StoredDynamicCapacity'}
assert 'Patchelf/Main' in linked and 'Patchelf/CLI/Flags' in linked
assert linked<=nodes.keys()

for rel,digest in links:
    if rel.startswith('.lake/packages/Cli/'):
        assert h(old/rel)==digest,(rel,"external Cli link input changed")
assert '.lake/build/lib/libpatchelf_posix.a' in objects
assert h(old/'.lake/build/lib/libpatchelf_posix.a')==h(new/'.lake/build/lib/libpatchelf_posix.a')
support={m:hexgit(new,m) for m in prior['support']};assert support==prior['support']
version=(new.parent/'version').read_bytes()
assert version==git(new,"show","HEAD:version") and version==(old.parent/'version').read_bytes()
report=dict(package_version=hashlib.sha256(version).hexdigest(),ffi=h(new/'.lake/build/lib/libpatchelf_posix.a'),commit=git(new,'rev-parse','HEAD').decode().strip(),parent_receipt=h(a.previous_bindings),
    exe=h(new/'.lake/build/bin/patchelf'),parent_exe=prior['native'],support=support,
    fresh=sorted(fresh),linked_modules=sorted(linked),modules=len(nodes),facets=len(products),link_records=links,
    present_bindings=sum(1 for n in nodes.values() for x in n['imports'] if x[2]),
    absent_bindings=[(m,x) for m,n in nodes.items() for x in n['imports'] if not x[2]],nodes=nodes)
assert (report['exe'],report['modules'],report['facets'],report['present_bindings'])==(receipt['native'],receipt['setups'],receipt['productFacets'],receipt['bindings'])
a.out.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
print(report['exe'],len(nodes),len(products),len(links),report['present_bindings'],len(report['absent_bindings']))
