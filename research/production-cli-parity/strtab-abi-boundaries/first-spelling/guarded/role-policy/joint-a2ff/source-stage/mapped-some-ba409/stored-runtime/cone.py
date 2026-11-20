"""Read actual direct import lists from pinned Lean and count each source once."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
for key in ("stage","production","sdk","output"):
    parser.add_argument("--"+key,type=Path,required=True)
parser.add_argument("endpoints",nargs="+")
args=parser.parse_args()
stage,prod,sdk,out=(p.resolve() for p in (args.stage,args.production,args.sdk,args.output))
roots={
    "research":(stage,stage),
    "patchelf":(prod/".lake/build/lib/lean",prod),
    "Cli":(prod/".lake/packages/Cli/.lake/build/lib/lean",prod/".lake/packages/Cli"),
    "Lean SDK":(sdk/"lib/lean",sdk/"src/lean"),
}
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(lib) for lib, _ in roots.values()))
records={}
def read(pair):
    owner, name=pair
    path=roots[owner][1]/(name.replace(".","/")+".lean")
    data=path.read_bytes()
    res=subprocess.run([sdk/"bin/lean","--deps",path],env=env,capture_output=True,text=True,check=True)
    parents=[]
    for dependency in res.stdout.splitlines():
        olean=Path(dependency).resolve()
        for category,(lib,_) in roots.items():
            if olean.is_relative_to(lib):
                parents.append((category,".".join(olean.relative_to(lib).with_suffix("").parts)))
                break
        else:
            raise ValueError(f"Unknown module {olean}")
    lines=data.splitlines()
    return {"owner":owner,"module":name,"sha256":hashlib.sha256(data).hexdigest(),"physical":len(lines),
            "nonblank":sum(bool(l.strip()) for l in lines),"dependencies":parents}
todo={("research",name) for name in args.endpoints}
with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
    while todo:
        fresh={key:record for key,record in zip(sorted(todo),pool.map(read,sorted(todo)))}
        records.update(fresh)
        todo={dep for row in fresh.values() for dep in row["dependencies"]} - records.keys()
def summarize(name):
    seen=set()
    stack=[("research",name)]
    while stack:
        current=stack.pop()
        if current not in seen:
            seen.add(current);stack.extend(records[current]["dependencies"])
    return {owner:{"modules":len(items),"physical":sum(x["physical"] for x in items),"nonblank":sum(x["nonblank"] for x in items)}
            for owner in roots if (items:=[records[x] for x in seen if x[0]==owner])}
result={"lean":subprocess.check_output([sdk/"bin/lean","--version"],text=True).strip(),
        "endpoints":{name:summarize(name) for name in args.endpoints},"modules":[records[key] for key in sorted(records)]}
out.write_text(json.dumps(result,separators=(",",":"))+"\n")
print(json.dumps(result["endpoints"],indent=2))
