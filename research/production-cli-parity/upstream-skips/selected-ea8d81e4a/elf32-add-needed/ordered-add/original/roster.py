"""Bind the actual compiler-selected source, artifacts and imports reachable from supplied roots."""
import gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
sdk,save,*roots=sys.argv[1:]
dirs=list(map(Path,os.environ['LEAN_PATH'].split(os.pathsep)))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows={}
def go(n):
    if n in rows:return
    rel=Path(*n.split('.'))
    base=next(d for d in dirs if (d/rel.with_suffix('.lean')).exists())
    p=base/rel;src=p.with_suffix('.lean')
    deps={}
    for f in subprocess.check_output([Path(sdk)/'lean','--deps',str(rel.with_suffix('.lean'))],cwd=base,text=True).splitlines():
        f=Path(f)
        if not f.is_absolute(): f=base/f
        for d in dirs:
            if f.is_relative_to(d):
                k='.'.join(f.relative_to(d).with_suffix('').parts);go(k)
                deps[k]=sha(f)
                assert rows[k]['facets']['.olean']==deps[k],(n,k)
                break
    lines=src.read_text().splitlines()
    rows[n]={'source':sha(src),'facets':{ext:sha(p.with_suffix(ext)) for ext in ('.olean','.ir','.olean.private','.olean.server') if p.with_suffix(ext).exists()},'physical':len(lines),'nonblank':sum(bool(x.strip()) for x in lines),'direct':deps}
def cost(ks):return [len(ks),sum(rows[k]['physical']for k in ks),sum(rows[k]['nonblank']for k in ks),sum(len(rows[k]['direct'])for k in ks)]
for n in roots:
    go(n);reached=set()
    def sub(k):
        if k in reached:return
        reached.add(k)
        for d in rows[k]['direct']:sub(d)
    sub(n);print(n,cost(reached),flush=True)
print('union',cost(rows))
Path(save).write_bytes(gzip.compress(json.dumps(rows,sort_keys=True).encode(),mtime=0))
