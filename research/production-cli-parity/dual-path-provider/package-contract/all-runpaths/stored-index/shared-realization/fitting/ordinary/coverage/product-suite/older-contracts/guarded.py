from pathlib import Path
import subprocess as sp,sys,gzip,json,hashlib,os,shutil
from functools import lru_cache
d=Path(__file__).resolve().parent
sdk=Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.29.1-linux_aarch64/bin'
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
lower=(d/'guarded').resolve();prior=d/'lower';summary={}
def build(key,oldfile,priorUpper,also=()):
    old=json.load(gzip.open(oldfile));w=d/('guarded-'+key);w.mkdir(exist_ok=True)
    roots=[w,*also,lower];env=os.environ|dict(LEAN_PATH=':'.join(map(str,roots)),PATH=str(sdk)+':'+os.environ['PATH'])
    rows={};fresh=[];reused=[]
    def paths(n):return Path(*n.split('.')).with_suffix('.lean')
    def go(n):
        if n in rows:return
        r=old[n];p=paths(n)
        for k in r['direct']:go(k)
        isproduct=(lower/p).exists();existing=next((j for j in also if (j/p).exists()),None)
        if isproduct:where=lower
        elif existing and not (priorUpper/p).exists():where=existing
        else:
            where=w;src=priorUpper/p
            assert h(src)==r['source'],n
            if not (w/p).exists(): os.link(src,w/p)
            priorArtifact=src.with_suffix('.olean')
            assert h(priorArtifact)==r.get('olean',r.get('facets',{}).get('.olean')),n
            if unchanged(n):
                for artifact in src.parent.glob(src.stem+'.*'):
                    target=(w/p).parent/artifact.name
                    if artifact.is_file() and not target.exists():os.link(artifact,target)
                reused.append(n)
            else:
                sp.run([sdk/'lean','-s','131072','-DwarningAsError=true','-o',p.with_suffix('.olean'),p],cwd=w,env=env,check=True)
                fresh.append(n)
        deps={}
        for line in sp.check_output([sdk/'lean','--deps',where/p],cwd=where,env=env,text=True).splitlines():
            target=Path(line).resolve()
            for root in roots:
                if target.is_relative_to(root):deps['.'.join(target.relative_to(root).with_suffix('').parts)]=h(target);break
        assert deps=={k:rows[k]['olean'] for k in r['direct']},n
        rows[n]=dict(source=h(where/p),olean=h((where/p).with_suffix('.olean')),direct=deps)
    @lru_cache(maxsize=None)
    def unchanged(n):
        r=old[n];p=paths(n)
        if (lower/p).exists():
            if h(lower/p)!=r['source'] or h((lower/p).with_suffix('.olean'))!=r.get('olean',r.get('facets',{}).get('.olean')):return False
        return all(unchanged(k) for k in r['direct'])
    for n in old:go(n)
    terminals={'cache':['OrdinaryCacheSource'],'add':['Registration','UsefulAdd','ReissuePublic'],'fixed':['FixedChain']}[key]
    for n in terminals:sp.run([sdk/'leanchecker',n],cwd=w,env=env,check=True)
    (d/'successor'/(key+'-bindings.gz')).write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
    summary[key]=dict(modules=len(rows),edges=sum(len(v['direct']) for v in rows.values()),fresh=fresh,reused=reused,kernels=terminals)
    return w
cache=build('cache',d/'cache-bindings.json.gz',d/'sources/cache/joined')
a=build('add',d/'observed.gz',d/'add-upper/base')
build('fixed',d/'chain.gz',d/'add-upper/fixed',[a])
(d/'successor/proofs.json').write_text(json.dumps(summary,indent=2)+'\n')
