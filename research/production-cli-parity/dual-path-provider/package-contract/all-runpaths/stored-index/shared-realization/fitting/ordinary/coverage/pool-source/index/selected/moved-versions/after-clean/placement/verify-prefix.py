"""Re-elaborate every available affected client from verified product sources."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

repo, base, work, lean, receipt = sys.argv[1:]
base, work = Path(base).resolve(),Path(work).resolve()
env = dict(os.environ, LEAN_PATH=str(work))
paths = {str(p.relative_to(base).with_suffix("")).replace("/","."):p for p in base.rglob("*.lean")}
def digest(b): return hashlib.sha256(b).hexdigest()
def run(*args, **kw):
    return subprocess.run(list(args), cwd=work,env=env,check=True,capture_output=True,**kw).stdout
def project_deps(text):
    return [m for m in re.findall(r"^(?:public\s+|private\s+|meta\s+)*import\s+(\S+)",text,re.M) if m in paths]
changed = {str(p.relative_to(work).with_suffix("")).replace("/",".") for p in work.rglob("*.lean") if p.read_bytes() != (base/p.relative_to(work)).read_bytes()}
records={}
def check(m):
    if m in records: return records[m]["rebuilt"]
    p=paths[m];rel=p.relative_to(base)
    source=p.read_bytes()
    if m.startswith("Patchelf."):
        original=subprocess.check_output(["git","-C",repo,"show",f"74a206848:lean/{rel}"])
        assert original==source,m
    new=work/rel
    src=new
    ds=project_deps(src.read_text())
    affected=any([check(n) for n in ds]) or m in changed
    if affected:
        new.parent.mkdir(exist_ok=True,parents=True)
        for ext in (".olean",".olean.private",".olean.server",".ir"):
            new.with_suffix(ext).unlink(missing_ok=True)
        flags=["-DwarningAsError=true","-DmaxHeartbeats=200000","-o",str(new.with_suffix(".olean")),str(new)]
        try: out=run(lean,*flags)
        except subprocess.CalledProcessError as e:
            print(m, e.stdout.decode(),e.stderr.decode(), flush=True);raise
        if out: print(m,out.decode(),flush=True)
    active=new
    bound=set(map(os.path.realpath,run(lean,"--deps",str(active)).decode().splitlines()))
    for n in ds:
        depbase=work
        facet=depbase/paths[n].relative_to(base).with_suffix(".olean")
        assert str(facet) in bound,(m,n,facet,bound)
    facets={ext:digest(active.with_suffix(ext).read_bytes()) for ext in [".olean",".olean.private",".olean.server",".ir"] if active.with_suffix(ext).exists()}
    records[m]=dict(rebuilt=affected,source=digest(active.read_bytes()),facets=facets,imports=ds)
    return affected
# Main includes the public flag runner and all of its reached imports.
for m in sorted(paths):check(m)
Path(receipt).write_text(json.dumps(records,sort_keys=True,indent=1)+"\n")
print("modules",len(records),"rebuilt",sum(r["rebuilt"] for r in records.values()),flush=True)
