"""Hash compiler-resolved project imports, sources and interface facets."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import gzip,hashlib,json,os,subprocess

FACETS=('.olean','.olean.private','.olean.server','.ir')
ROOTS=('Patchelf.Main','CachePublication')
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def path(n):
    return Path(*n.split('.')).with_suffix('.lean')
def environment(sdk,up,lo):
    return dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}",LEAN_PATH=f'{up}:{lo}')
def source(n,up,lo):
    return (lo if n.startswith(('Patchelf.','Cli.')) else up)/path(n)

def collect(sdk,up,lo):
    todo,seen=set(ROOTS),{}
    env=environment(sdk,up,lo)
    def row(n):
        f=source(n,up,lo)
        deps=subprocess.check_output([sdk/'lean','--deps',f],env=env,text=True).splitlines()
        imports=['.'.join(p.relative_to(t).with_suffix('').parts) for raw in deps for p in [Path(raw)]
                 for t in [up,lo] if p.is_relative_to(t)]
        facets={x:digest(f.with_suffix(x)) for x in FACETS if f.with_suffix(x).is_file()}
        assert '.olean' in facets,n
        return dict(source=digest(f),imports=sorted(set(imports)),facets=facets,lines=len(f.read_bytes().splitlines()))
    with ThreadPoolExecutor(6) as pool:
        while todo:
            ns=sorted(todo)
            seen.update(zip(ns,pool.map(row,ns)))
            todo={d for n in ns for d in seen[n]['imports']}-seen.keys()
    return seen

def cone(g,roots):
    pending,used=set(roots),set()
    while pending:
        n=pending.pop()
        used.add(n)
        pending.update(set(g[n]['imports'])-used)
    return used
def counts(g,roots):
    used=cone(g,roots)
    return [len(used),sum(g[n]['lines'] for n in used),sum(len(set(g[n]['imports'])) for n in used)]
def product(directory):
    baseline=json.loads(gzip.decompress((directory.parent/'bindings.json.gz').read_bytes()))
    return baseline|json.loads((directory/'bindings-delta.json').read_text())
