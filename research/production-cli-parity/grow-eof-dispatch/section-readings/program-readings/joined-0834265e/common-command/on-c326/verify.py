"""Compile only research modules, against the exact product interfaces used by the c326 Lake build."""
import concurrent.futures as cf
import graphlib, gzip, hashlib, json, os, shutil, subprocess as sp, sys
from pathlib import Path

d,lean,native,sdk=map(lambda a:Path(a).resolve(),sys.argv[1:5])
w=d/'joined';log=d/'logs';log.mkdir(exist_ok=True)
prior=json.load(gzip.open(d/'previous/bindings.json.gz'));n=json.load(gzip.open(native))
assert n['revision']=='c326f2bad8e2cdefff446e7c8ed096d463d9a195'
assert len(n['roots'])==156 and len(prior)==326
def stem(k):return Path(*k.split('.'))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def alias(infile,outfile):
    assert infile.is_file()
    outfile.parent.mkdir(parents=True,exist_ok=True)
    if not outfile.exists():outfile.symlink_to(infile)
    assert outfile.samefile(infile)
def gitblob(k,root):return sp.check_output(['git','-C',root,'show',n['cli']+':'+str(stem(k).with_suffix('.lean'))])
for k,root_hash in n['roots'].items():
    external=k.startswith('Cli.')
    pkg=lean/'.lake/packages/Cli' if external else lean
    f=stem(k);source=pkg/f.with_suffix('.lean')
    expected=(hashlib.sha256(gitblob(k,pkg)).hexdigest() if external and (pkg/'.git').exists()
              else prior[k]['source'] if external else n['sources']['lean/'+f.with_suffix('.lean').as_posix()])
    assert sha(source)==expected,k
    alias(source,w/f.with_suffix('.lean'))
    for ext in ['.olean','.olean.private','.olean.server','.ir']:
        art=pkg/'.lake/build/lib/lean'/f.with_suffix(ext)
        if not art.exists():continue
        expected=n['artifacts'].get(str(art.relative_to(lean)))
        if ext=='.olean':assert sha(art)==root_hash,k
        if expected is not None:assert sha(art)==expected,k
        alias(art,w/f.with_suffix(ext))
env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=str(w),PREFIX_INPUT=str(d/'original.elf'))
upper=set(prior)-n['roots'].keys()
order=graphlib.TopologicalSorter({k:set(prior[k]['direct'])&upper for k in upper})
def compile_one(k):
    src=w/(k+'.lean');assert sha(src)==prior[k]['source'],k
    stamp=log/(k+'.done')
    inputs=[sha(src),{j:sha(w/stem(j).with_suffix('.olean'))for j in prior[k]['direct']}]
    if stamp.exists() and (w/(k+'.olean')).exists() and json.loads(stamp.read_text())==inputs:return
    r=sp.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',k+'.olean',k+'.lean'],cwd=w,env=env,capture_output=True,text=True)
    (log/(k+'.log')).write_text(r.stdout+r.stderr)
    if r.returncode or 'sorryAx' in r.stdout:raise ValueError(f'{k}\n{r.stdout[:3000]}\n{r.stderr[:1500]}')
    gold={'PublicWidthCases':'width-expected.log','CrossedCases':'cross-expected.log'}.get(k)
    if gold:assert r.stdout==(d/'previous'/gold).read_text() and not r.stderr,k
    stamp.write_text(json.dumps(inputs));print(k,flush=True)
order.prepare();jobs={}
with cf.ThreadPoolExecutor(max_workers=4) as ex:
    while order.is_active():
        for k in order.get_ready():jobs[ex.submit(compile_one,k)]=k
        for f in cf.wait(jobs,return_when=cf.FIRST_COMPLETED)[0]:
            k=jobs.pop(f);f.result();order.done(k)
def read_one(k):
    f=w/stem(k).with_suffix('.lean')
    actual={}
    for s in sp.check_output([sdk/'lean','--deps',f.relative_to(w)],cwd=w,env=env,text=True).splitlines():
        p=Path(s)
        if p.is_relative_to(w):actual['.'.join(p.relative_to(w).with_suffix('').parts)]=sha(p)
    assert actual.keys()==prior[k]['direct'].keys(),(k,actual,prior[k]['direct'])
    lines=f.read_text().splitlines()
    return k,dict(source=sha(f),artifact=sha(f.with_suffix('.olean')),facets={ext:sha(f.with_suffix(ext))for ext in ['.ir','.olean.private','.olean.server']if f.with_suffix(ext).is_file()},direct=actual,physical=len(lines),nonblank=sum(bool(s.strip())for s in lines))
with cf.ThreadPoolExecutor(max_workers=4)as ex:rows=dict(ex.map(read_one,prior))
for k,r in rows.items():
    assert all(rows[j]['artifact']==x for j,x in r['direct'].items())
def closure(k):
    result=set()
    def visit(j):
        if j not in result:
            result.add(j)
            for x in rows[j]['direct']:visit(x)
    visit(k);return result-{k}
for k in n['roots']:
    assert closure(k)==set(n['setups'][k]['imports']),k
(d/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
shutil.copyfile(d/'previous/CacheDefault.lean',w/'CacheDefault.lean')
sp.run([sdk/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=w,env=env,check=True)
kernels=['ThreeCommands','PackageCommands','GroupMain','PublicFile','Standalone','PublicFamily','WidthPublication','CrossedCommand','CrossedSource','Patchelf','CacheDefault']
kernel_env=dict(env,LEAN_PATH=os.pathsep.join(map(str,[w,lean/'.lake/build/lib/lean',lean/'.lake/packages/Cli/.lake/build/lib/lean'])))
sp.run([sdk/'leanchecker',*kernels],cwd=w,env=kernel_env,check=True)
print('PASS',len(rows),len(upper),sum(len(x['direct'])for x in rows.values()),len(kernels),flush=True)
