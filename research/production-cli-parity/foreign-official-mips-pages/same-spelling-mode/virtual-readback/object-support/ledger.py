"""Record actual direct imports and the exact selected source/artifact cone."""
from pathlib import Path
import gzip,hashlib,json,os,subprocess,sys
local, cap, sdk = map(lambda x:Path(x).resolve(),sys.argv[1:])
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
libs=[local,cap/'lib',cap/'lower/lib']
sources=[local,cap/'src',cap/'lower/src']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),PATH=str(sdk/'bin')+os.pathsep+os.environ['PATH'])
reg={}
def visit(n):
    if n in reg:return
    rel=Path(*n.split('.')); src=next((s/rel).with_suffix('.lean') for s in sources if (s/rel).with_suffix('.lean').is_file())
    o=next((s/rel).with_suffix('.olean') for s in libs if (s/rel).with_suffix('.olean').is_file())
    imports={}
    for dep in subprocess.check_output([sdk/'bin/lean','--deps',src], cwd=local,env=env,text=True).splitlines():
        d=Path(dep)
        if d.is_relative_to(sdk/'lib/lean'): continue
        k=next('.'.join(d.relative_to(s).with_suffix('').parts) for s in libs if d.is_relative_to(s)); visit(k);assert H(d)==reg[k]['olean'];imports[k]=H(d)
    lines=src.read_bytes().splitlines()
    reg[n]={'source':H(src),'olean':H(o),'imports':imports,'physical':len(lines),'nonblank':sum(bool(l.strip()) for l in lines)}
visit('ModeObjectCapture')
(local/'objects-ledger.json.gz').write_bytes(gzip.compress(json.dumps(reg,sort_keys=True).encode(),mtime=0))
print(len(reg),sum(r['physical'] for r in reg.values()),sum(r['nonblank'] for r in reg.values()),sum(len(r['imports']) for r in reg.values()))
