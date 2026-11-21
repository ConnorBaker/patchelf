import gzip,hashlib,json,os,subprocess,sys
from pathlib import Path
sdk,out,tiers,root=sys.argv[1:];sdk=Path(sdk);roots=[Path(p) for p in tiers.split(':')]
def H(b):return hashlib.sha256(b).hexdigest()
seen={}
def visit(f):
    where=max((p for p in roots if f.is_relative_to(p)),key=lambda p:len(p.parts))
    rel=f.relative_to(where).with_suffix('')
    n='.'.join(rel.parts)
    if n in seen:
        assert seen[n]['artifact']==H(f.read_bytes()),n
        return
    src=f.with_suffix('.lean')
    if not src.exists():
        src=where.parent/'src'/rel.with_suffix('.lean')
    assert src.is_file(),src
    deps={}
    for s in subprocess.check_output([sdk/'bin/lean','--deps',str(src)],env=dict(os.environ,LEAN_PATH=tiers),cwd=src.parent,text=True).splitlines():
        d=Path(s); assert d.is_file(),d
        if not d.is_relative_to(sdk):
            visit(d)
            dep='.'.join(d.relative_to(max((p for p in roots if d.is_relative_to(p)),key=lambda p:len(p.parts))).with_suffix('').parts)
            deps[dep]=H(d.read_bytes())
    text=src.read_bytes();seen[n]=dict(source=H(text),artifact=H(f.read_bytes()),direct=deps,physical=len(text.splitlines()),nonblank=sum(bool(x.strip()) for x in text.splitlines()))
visit(next(p/Path(root.replace('.','/')+'.olean') for p in roots if (p/Path(root.replace('.','/')+'.olean')).exists()))
Path(out).write_bytes(gzip.compress(json.dumps(seen,sort_keys=True).encode(),mtime=0))
print(root,len(seen),sum(v['physical'] for v in seen.values()),sum(len(v['direct']) for v in seen.values()))
