"""Count the actual roots from explicit files in an artifact-consistent compiler setup."""
from pathlib import Path
import argparse, concurrent.futures, functools, gzip, hashlib, json, os, subprocess

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--sdk",required=True,type=Path)
args.add_argument("--catalogue",required=True,type=Path,help="JSON map from module name to exact source path and source SHA")
args.add_argument("--lib",action="append",required=True,type=Path,help="ordered project artifact directories")
args.add_argument("--out",type=Path,required=True)
args.add_argument("roots",nargs="+")
a=args.parse_args()
sdk=a.sdk.resolve()
libs=list(map(Path.resolve, a.lib))
catalogue=json.loads(a.catalogue.read_text())
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
def describe(m):
    listed=catalogue[m]
    source=Path(listed['file']).resolve()
    assert sha(source)==listed['sha256'],m
    raw=subprocess.check_output([sdk/'bin/lean','--deps',source],env=env,text=True).splitlines()
    deps=[]
    std=[]
    for line in raw:
        file=Path(line)
        if file.is_relative_to(sdk/'lib/lean'):
            std.append(str(file.relative_to(sdk/'lib/lean')))
        else:
            lib=next(lib for lib in libs if file.is_relative_to(lib))
            deps.append(str(file.relative_to(lib).with_suffix('')))
    lib=next(lib for lib in libs if (lib/(m+'.olean')).exists())
    facets={ext:sha(lib/(m+ext)) for ext in ('.olean','.olean.private','.olean.server','.ir') if (lib/(m+ext)).exists()}
    assert facets['.olean']==listed['artifact'],m
    lines=source.read_bytes().splitlines()
    return dict(owner=listed['owner'],sha256=listed['sha256'],facets=facets,deps=deps,sdk=std,
                physical=len(lines),nonblank=sum(bool(x.strip()) for x in lines))
q=set(a.roots);nodes={}
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    while q:
        todo=sorted(q);nodes.update(zip(todo,pool.map(describe,todo)))
        q={dep for m in todo for dep in nodes[m]['deps']}-nodes.keys()
@functools.cache
def closure(m):
    return {m}.union(*(closure(dep) for dep in nodes[m]['deps']))
def count(ms):
    return {k:[len(part),sum(nodes[m]['physical'] for m in part),sum(nodes[m]['nonblank'] for m in part)]
            for k in ('production','research','Cli') for part in [[m for m in ms if nodes[m]['owner']==k]]}
report=dict(roots={m:count(closure(m)) for m in a.roots},union=count(nodes),transitive=sum(len(closure(m))-1 for m in nodes),direct=sum(len(n['deps']) for n in nodes.values()),nodes=nodes)
a.out.write_bytes(gzip.compress(json.dumps(report,sort_keys=True).encode(),mtime=0))
print(json.dumps({k:v for k,v in report.items() if k!='nodes'},indent=2))
