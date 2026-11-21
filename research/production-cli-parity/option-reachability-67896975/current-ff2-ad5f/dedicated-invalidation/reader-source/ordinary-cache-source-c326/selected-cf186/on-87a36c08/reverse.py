from pathlib import Path
import concurrent.futures,gzip,hashlib,json,os,shutil,subprocess,sys,graphlib
d,sdk=map(lambda p:Path(p).resolve(),sys.argv[1:]);w=d/'lib';prev=d.parent/'lib';logs=d/'logs';logs.mkdir(exist_ok=True)
old=json.load(gzip.open(d.parent/'selected.json.gz'));lower=json.load(gzip.open(d/'lower.json.gz'))
research={k:r for k,r in old.items()if not k.startswith(('Patchelf.','Cli.'))}
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def st(k):return Path(*k.split('.'))
def facets(f):
    return {x:sha(f.with_suffix(x)) for x in ['.olean','.ir','.olean.private','.olean.server'] if f.with_suffix(x).is_file()}
def copy(f,o):
    if not o.exists():
        try: os.link(f.resolve(),o)
        except OSError:shutil.copyfile(f,o)
    assert sha(f)==sha(o)
for k,r in research.items():
    p=prev/(k+'.lean');assert sha(p)==r['source']
    update=d/(k+'.lean')
    if update.exists():
        assert k=='FilePrefix'
        dest=w/p.name;dest.unlink(missing_ok=True);copy(update,dest)
    else:copy(p,w/p.name)
prefix=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+':'+os.environ['PATH'])
graph={}
for k,r in lower.items():
    p=(w/st(k)).with_suffix('.lean')
    assert {'.lean':sha(p),**facets(p)}==r['digests']
    graph[k]=dict(source=sha(p),facets=facets(p),direct=r['direct'],physical=len(p.read_text().splitlines()),nonblank=sum(bool(l.strip())for l in p.read_text().splitlines()))
actions={}
def changed(k):
    if k not in old:return True
    r=graph[k]
    return any(r[t]!=old[k][t]for t in ['facets','source','direct']) or any(changed(d)for d in r['direct'])
from functools import lru_cache
changed=lru_cache(None)(changed)
def run(k):
    orig=research[k];p=w/(k+'.lean');dependent={n:graph[n]['facets']['.olean']for n in orig['direct']}
    other=d/'shared'/(k+'.check');out=p.with_suffix('.olean')
    if out.is_file() and (logs/(k+'.ok')).is_file() and json.loads((logs/(k+'.ok')).read_text())==[sha(p),dependent]:
        action='strict rebuild'
    elif sha(p)==orig['source'] and not any(changed(n)for n in dependent):
        for ex in orig['facets']:copy((prev/k).with_suffix(ex),p.with_suffix(ex))
        action='unchanged complete prior graph'
    elif other.exists() and json.loads(other.read_text())==[sha(p),dependent]:
        # These six proofs have the same source ancestry in both research families.
        assert k not in ['ModeChain','ModeVirtualFrame']
        for ex in facets(d/'shared'/(k+'.lean')):copy((d/'shared'/k).with_suffix(ex),p.with_suffix(ex))
        action='shared 87a compiler'
    else:
        proc=subprocess.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',out.name,p.name],cwd=w,env=prefix,capture_output=True,text=True)
        (logs/(k+'.log')).write_text(proc.stdout+proc.stderr)
        if proc.returncode or 'sorryAx' in proc.stdout:return False
        action='strict rebuild'
        (logs/(k+'.ok')).write_text(json.dumps([sha(p),dependent]))
    graph[k]=dict(source=sha(p),facets=facets(p),direct=dependent,physical=len(p.read_text().splitlines()),nonblank=sum(bool(l.strip())for l in p.read_text().splitlines()));actions[k]=action
    return True
order=graphlib.TopologicalSorter({k:set(r['direct'])&research.keys() for k,r in research.items()});order.prepare();pending={};failed=set();blocked=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while order.is_active():
        for k in order.get_ready():
            if set(research[k]['direct'])&(failed|blocked):blocked.add(k);order.done(k)
            else:pending[pool.submit(run,k)]=k
        if pending:
            for f in concurrent.futures.wait(pending,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                k=pending.pop(f)
                if not f.result():failed.add(k);print('FAIL',k,flush=True)
                order.done(k)
if failed:raise SystemExit(str((sorted(failed),sorted(blocked))))
def check(k):
    refs={}
    for z in subprocess.check_output([sdk/'lean','--deps',st(k).with_suffix('.lean')],cwd=w,env=prefix,text=True).splitlines():
        f=Path(z)
        if f.is_relative_to(w):refs['.'.join(f.relative_to(w).with_suffix('').parts)]=sha(f)
    assert refs==graph[k]['direct'],k
with concurrent.futures.ThreadPoolExecutor(max_workers=4)as pool:list(pool.map(check,graph))
assert all(graph[k]['facets']['.olean']==h for r in graph.values() for k,h in r['direct'].items())
for k in ['Primary','EraseAfterSource','OrdinaryCacheSource']:subprocess.run([sdk/'leanchecker',k],cwd=w,env=prefix,check=True)
(d/'bindings.json.gz').write_bytes(gzip.compress(json.dumps(graph,sort_keys=True).encode(),mtime=0))
(d/'actions.json').write_text(json.dumps(actions,sort_keys=True,indent=2)+'\n')
from collections import Counter
print('PASS',len(graph),sum(len(r['direct'])for r in graph.values()),Counter(actions.values()))
