"""Walk the Lean compiler's actual source imports, including the two shared proof tiers."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("sdk",type=Path)
p.add_argument("output",type=Path)
p.add_argument("roots",nargs="+")
p.add_argument("--prefix",action="append",required=True,type=Path)
a=p.parse_args()
sdk=a.sdk.resolve()
prefix=[d.resolve() for d in a.prefix]
env=os.environ|{"LEAN_PATH":":".join(map(str,prefix)), "PATH":str(sdk)+":"+os.environ["PATH"]}
records={}
def digest(b): return hashlib.sha256(b).hexdigest()
def module(f):
    for d in prefix:
        if f.is_relative_to(d): return ".".join(f.relative_to(d).with_suffix("").parts)
def file(n):
    rel=Path(*n.split(".")).with_suffix(".lean")
    return next(d/rel for d in prefix if (d/rel).is_file())
def visit(n):
    if n in records:return
    f=file(n)
    imports=subprocess.check_output([sdk/"lean","--deps",f],env=env,text=True).splitlines()
    deps={}
    for name in imports:
        q=Path(name);m=module(q)
        if m:
            visit(m)
            h=digest(q.read_bytes())
            assert records[m]["olean"]==h,(n,m)
            deps[m]=h
    src=f.read_bytes()
    records[n]={"source":digest(src),"olean":digest(f.with_suffix(".olean").read_bytes()),"physical":len(src.splitlines()),
                "nonblank":sum(bool(line.strip()) for line in src.splitlines()),"deps":deps}
for n in a.roots:visit(n)
def closure(n,s):
    if n in s:return
    s.add(n)
    for m in records[n]["deps"]:closure(m,s)
for n in a.roots:
    s=set(); closure(n,s)
    print(n,len(s),sum(records[m]["physical"] for m in s),sum(records[m]["nonblank"] for m in s),sum(len(records[m]["deps"]) for m in s))
with gzip.GzipFile(a.output,"wb",mtime=0) as out:out.write(json.dumps(records,sort_keys=True).encode())
