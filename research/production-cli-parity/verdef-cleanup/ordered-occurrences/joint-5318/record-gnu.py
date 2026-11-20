"""Inventory the actual GNU and all-input proof compiler imports and check them together."""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for name in ("sdk","project","gnu","out"):
    p.add_argument("--"+name,type=Path,required=True)
a=p.parse_args()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
prod=a.project.resolve()
sdk=a.sdk.resolve();core=sdk/"lib/lean";lib=prod/".lake/build/lib/lean";cli=prod/".lake/packages/Cli/.lake/build/lib/lean"
manifest=json.loads((a.gnu/"proof/sources.json").read_text())
result={}
for k,names in [("equivalence",["Snapshot","Equivalence","Caller","Audit"]),("cleanup",[o["module"] for o in manifest["modules"]])]:
    d=(a.gnu/k).resolve();root={k:d,"production":lib,"sdk":core,"Cli":cli};env=dict(PATH=os.environ["PATH"],HOME=os.environ["HOME"],LEAN_PATH=os.pathsep.join(map(str,[d,lib,cli])))
    group={}
    for n in names:
        f=d/(n+".lean")
        ds=subprocess.check_output([sdk/"bin/lean","--deps",f.name],cwd=d,env=env,text=True).splitlines()
        bound={}
        for s in ds:
            r=Path(s).resolve()
            domain,folder=next((key,root) for key,root in root.items() if r.is_relative_to(root))
            bound[domain+":"+r.relative_to(folder).as_posix()]=sha(r)
        group[n]={"source":sha(f),"olean":sha(d/(n+".olean")),"imports":bound}
    for n,v in group.items():
        for key,h in v["imports"].items():
            dom,name=key.split(":",1)
            assert sha(root[dom]/name)==h
            if dom==k:assert group[Path(name).stem]["olean"]==h
    result[k]=group
a.out.write_text(json.dumps(result,indent=2)+"\n")
