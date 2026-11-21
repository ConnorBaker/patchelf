"""rebind.py RESEARCH_TREE SDK_BIN MAIN_TIER MAIN_LEDGER NEW_DIR"""
import concurrent.futures, gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile
from graphlib import TopologicalSorter
from pathlib import Path
repo,sdk,donor,lower,d=map(lambda x:Path(x).resolve(),sys.argv[1:])
here=Path(__file__).resolve().parent
base=repo/'research/production-cli-parity/provider-name-retention'
upper=base/'source-public/integrated-42bf'
previous=upper.parent/'integrated-b192'
old=upper.parent/'partial-joined'
def load(f):return json.load(gzip.open(f))
def git(c,p):return subprocess.check_output(['git','-C',repo,'show',c+':'+str(p)])
def sha(b):return hashlib.sha256(b).hexdigest()
def readsha(f):return sha(f.read_bytes())
table=load(upper/'bindings.json.gz')
routes=load(old/'routes.json.gz')
main=load(lower)
assert main==load(here/'main.json.gz')
w=d/'work';w.mkdir(exist_ok=True,parents=True)
env={**os.environ,'LEAN_PATH':str(w),'PATH':str(sdk)+':'+os.environ['PATH']}
archive=tarfile.open(fileobj=io.BytesIO(git(*routes['archive'])))
def rel(m):return Path(*m.split('.')).with_suffix('.lean')
def parent(m,route):
    kind,*v=route
    if kind=='git':return git(*v)
    if kind=='archive':return archive.extractfile(v[0]).read()
    if kind=='file':return (old/'source'/v[0]).read_bytes()
    if kind=='patch':
        import tempfile
        with tempfile.TemporaryDirectory() as t:
            f=Path(t)/rel(m);f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(parent(m,v[0]))
            subprocess.run(['patch','--silent','-p1','-i',old/'source'/v[1]],cwd=t,check=True)
            return f.read_bytes()
    if kind=='product':return git(routes['product'],'lean/'+str(rel(m)))
    raise ValueError(route)
terminal='research/lean-api-audits/mixed-plan-feasibility/provider-commutation/terminal-cache/'
for m in table.keys()-main.keys():
    f=rel(m)
    if (upper/'src'/f.name).is_file():s=(upper/'src'/f.name).read_bytes()
    elif m in ('Guard','Closure'):s=git('2ccaab9d305533e26d12cb2ffde61ffe86c76937',terminal+m+'.lean')
    elif m=='Shared':s=git('ad12c5fbc0888486e0b7e2ce8d33e232c251872d',terminal+'wp/Shared.lean')
    else:s=parent(m,routes['routes'][m])
    assert sha(s)==table[m]['source'],m
    dest=w/f;dest.parent.mkdir(exist_ok=True,parents=True)
    dest.write_bytes(s)
subprocess.run(['patch','--silent','-p1','-i',previous/'BareCommand.patch'],cwd=w,check=True)
subprocess.run(['patch','--silent','-p1','-i',here/'provider/source.patch'],cwd=w,check=True)
for m,row in main.items():
    f=rel(m)
    if m.startswith('Patchelf.'):
        for revision in ["ceeccc32e09d31d8a2d84a4bc87a138b0ee14b94"]:
            assert sha(git(revision,'lean/'+str(f)))==row['source'],(revision,m)
    expected={'.lean':row['source'],**row['facets']}
    for suffix,h in expected.items():
        file=f.with_suffix(suffix);src=donor/file;out=w/file
        assert readsha(src)==h,(m,suffix)
        out.parent.mkdir(exist_ok=True,parents=True)
        if not out.exists():
            try:os.link(src.resolve(),out)
            except OSError:shutil.copyfile(src,out)
(d/'version').write_bytes(git('c5b5a9143c1ee13596fdb48b09936602520f6df8','version'))
(d/'copied').touch()
mods=set(main)|set(table)
def deps(m):
    raw=subprocess.check_output([sdk/'lean','--deps',rel(m)],cwd=w,env=env,text=True)
    return m,{'.'.join(p.relative_to(w).with_suffix('').parts) for p in map(Path,raw.splitlines()) if p.is_relative_to(w)}
# lean --deps resolves names only for compiled dependencies. Begin with the historical upper order.
new=set(mods)-set(main)
order=TopologicalSorter({m:((set(table.get(m,{}).get('deps',{})) & new)) for m in new})
order.prepare()
def build(m):
    p=rel(m)
    with (d/(m+'.log')).open('w') as log:
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',p.with_suffix('.olean'),p],cwd=w,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    active={}
    while order.is_active():
        for m in order.get_ready():active[pool.submit(build,m)]=m
        done,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
        for f in done:f.result();order.done(active.pop(f))
records={}
for m in sorted(mods):
    f=w/rel(m); _,ds=deps(m)
    expected=(main[m]['direct'] if m in main else table[m]['deps'])
    assert ds==set(expected),m
    if m in main: assert all(readsha((w/rel(n)).with_suffix('.olean'))==h for n,h in expected.items()),m
    facets={s:readsha(f.with_suffix(s)) for s in ['.lean','.olean','.olean.private','.olean.server','.ir'] if f.with_suffix(s).is_file()}
    lines=f.read_bytes().splitlines()
    records[m]=dict(source=facets['.lean'],artifact=facets['.olean'],facets=facets,deps={n:readsha((w/rel(n)).with_suffix('.olean')) for n in ds},physical=len(lines),nonblank=sum(bool(l.strip())for l in lines))
(d/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(records,sort_keys=True).encode(),mtime=0))
assert records==load(here/'provider/bindings.json.gz'), 'public bindings differ'
parent_records=load(previous/'bindings.json.gz')
for m in ['Closure','ChangedProvider','StandaloneProvider','Shared']:subprocess.run([sdk/'leanchecker',m],cwd=w,env=env,check=True)
print('PASS verified',len(records),'modules and',sum(len(r['deps'])for r in records.values()),'edges',flush=True)
