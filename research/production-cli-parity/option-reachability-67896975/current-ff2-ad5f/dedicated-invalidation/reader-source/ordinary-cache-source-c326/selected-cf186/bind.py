"""Transport an actual source-qualified cache removal cone to the selected 31d92/cf186 product."""
import argparse, concurrent.futures, gzip, hashlib, json, os, shutil, subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for arg in ['repo','sdk','stage','owner','ledger']:p.add_argument('--'+arg,type=Path,required=True)
a=p.parse_args();root=a.stage.resolve();w=root/'lib';w.mkdir(exist_ok=True,parents=True)
owner=a.owner.resolve()
sources=json.load(gzip.open(owner/'sources.json.gz'))
allfacets=json.load(gzip.open(owner/'facets.json.gz'))
repo=a.repo.resolve();sdk=a.sdk.resolve()
selected='cf186a435416ab49a213ca78c4db4dac9cc227de'
prior='c326f2bad8e2cdefff446e7c8ed096d463d9a195'
auth='2741be5814542818603565736f072a2d72966f89:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-31d92/bindings.json.gz'
prefix='64755bf5a:research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/role-transport/ordinary-prefix/bindings.json.gz'
git=lambda *args:subprocess.check_output(['git','-C',repo,*args])
selected_nodes=json.loads(gzip.decompress(git('show',auth)))
primary=json.loads(gzip.decompress(git('show',prefix)))['nodes']
m=json.load(gzip.open(a.ledger));m=m.get('nodes',m)
sha=lambda b:hashlib.sha256(b).hexdigest()
def rel(n):return Path(*n.split('.'))
def reach(n,seen):
    if n in seen:return
    seen.add(n)
    for dep in m[n]['deps']:reach(dep,seen)
names=set();reach('OrdinaryCacheSource',names)
assert git('diff','--name-only',prior,selected,'--','lean/Patchelf','lean/Patchelf.lean').decode().splitlines()==['lean/Patchelf/Elf/ByteRoundtrip.lean']
assert 'Patchelf.Elf.ByteRoundtrip' not in names
artifact_paths=[owner/'lib']
def copy_image(n):
    r=m[n]; stem=rel(n)
    def choose(paths,ext,digest):
        matches=[p/stem.with_suffix(ext) for p in paths if (p/stem.with_suffix(ext)).is_file()]
        return next(p for p in matches if sha(p.read_bytes())==digest)
    ah=r.get('artifact') or r['artifacts']['.olean']
    obj=choose(artifact_paths,'.olean',ah)
    content=sources[n].encode()
    assert sha(content)==r['source']
    if n.startswith('Patchelf.'):
        assert git('show',selected+':lean/'+str(stem.with_suffix('.lean')))==content
    out=w/stem.with_suffix('.lean');out.parent.mkdir(parents=True,exist_ok=True)
    def install(f,ext):
        dest=out.with_suffix(ext)
        if dest.exists():assert dest.read_bytes()==f.read_bytes()
        else:
            try:os.link(f.resolve(),dest)
            except OSError:shutil.copyfile(f,dest)
        return sha(dest.read_bytes())
    out.write_bytes(content);h=sha(out.read_bytes())
    facets={ex:install(obj.with_suffix(ex),ex) for ex in ['.olean','.ir','.olean.private','.olean.server'] if obj.with_suffix(ex).is_file()}
    assert facets==allfacets[n],n
    if n in selected_nodes and n not in ['ModeVirtualFrame','ModeChain']:
        s=selected_nodes[n]
        assert s['source']==h and s['direct']==r['deps']
        assert facets=={'.olean':s['artifact'],**s['facets']},n
    if n=='ModeChain':
        assert selected_nodes[n]['source']==h and selected_nodes[n]['artifact']==ah and selected_nodes[n]['direct']!=r['deps'] and primary[n]['deps']==r['deps']
    if n=='ModeVirtualFrame':
        assert selected_nodes[n]['source']!=h and primary[n]['source']==h
    if n in primary:
        t=primary[n]
        assert t['source']==h and t['deps']==r['deps'] and all(facets[k]==v for k,v in t['artifacts'].items()),n
    assert facets['.olean']==ah
    return n,dict(source=h,facets=facets,direct=r['deps'],physical=len(content.decode().splitlines()),nonblank=sum(bool(line.strip())for line in content.decode().splitlines()))
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as pool:graph=dict(pool.map(copy_image,sorted(names)))
(root/'physical-copy.done').write_text('All source and interface files independently materialized.\n')
env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
def audit(n):
    found={}
    for line in subprocess.check_output([sdk/'lean','--deps',rel(n).with_suffix('.lean')],cwd=w,env=env,text=True).splitlines():
        p=Path(line)
        if p.is_relative_to(w):found['.'.join(p.relative_to(w).with_suffix('').parts)]=sha(p.read_bytes())
    assert found==graph[n]['direct']
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as pool:list(pool.map(audit,sorted(names)))
assert all(graph[dep]['facets']['.olean']==v for r in graph.values() for dep,v in r['direct'].items())
for n in ['OrdinaryCacheSource','EraseAfterSource','Primary']:
    out=subprocess.run([sdk/'leanchecker',n],cwd=w,env=env,capture_output=True,text=True,check=True)
    assert not out.stderr
before=graph['OrdinaryCacheSource']['facets']['.olean']
out=subprocess.run([sdk/'lean','-DwarningAsError=true','-o','OrdinaryCacheSource.rebuilt.olean','OrdinaryCacheSource.lean'],cwd=w,env=env,capture_output=True,text=True,check=True)
assert 'sorryAx' not in out.stdout and not out.stderr
assert sha((w/'OrdinaryCacheSource.rebuilt.olean').read_bytes())==before
(root/'kernel.log').write_text(out.stdout)
(root/'selected.json.gz').write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
res=dict(source=selected,prior=prior,roots=['OrdinaryCacheSource','EraseAfterSource','Primary'],modules=len(graph),direct=sum(len(r['direct'])for r in graph.values()),physical=sum(r['physical'] for r in graph.values()),nonblank=sum(r['nonblank'] for r in graph.values()),sourceAndFacets=sum(1+len(r['facets'])for r in graph.values()),sharedSelected=len(names&selected_nodes.keys())-2,differentResearchModule={'name':'ModeVirtualFrame','cacheSource':graph['ModeVirtualFrame']['source'],'otherCommandSource':selected_nodes['ModeVirtualFrame']['source']},sharedPrimary=len(names&primary.keys()),matchedRootOlean=before)
(root/'result.json').write_text(json.dumps(res,indent=2)+'\n');print(res)
