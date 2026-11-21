from pathlib import Path
import gzip,hashlib,json,os,subprocess,sys
stages=list(map(Path,os.environ['LEAN_PATH'].split(':')))
results={}
def route(k,ext):
    rel=Path(*k.split('.')).with_suffix(ext)
    return next(p/rel for p in stages if (p/rel).is_file())
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def visit(k):
    if k in results:return
    src=route(k,'.lean')
    lines=subprocess.check_output(['lean','--deps',str(src)],text=True,env=os.environ).splitlines()
    names=[]
    for item in map(Path,lines):
        for d in stages:
            if item.is_relative_to(d):
                n='.'.join(item.relative_to(d).with_suffix('').parts);names.append(n);break
    for n in names:visit(n)
    results[k]=dict(source=digest(src),artifact=digest(route(k,'.olean')),physical=len(src.read_bytes().splitlines()),deps={n:results[n]['artifact'] for n in names})
for k in sys.argv[2:]:visit(k)
Path(sys.argv[1]).write_bytes(gzip.compress(json.dumps(results,sort_keys=True).encode(),mtime=0))
print(len(results),sum(x['physical'] for x in results.values()),sum(len(x['deps']) for x in results.values()))
