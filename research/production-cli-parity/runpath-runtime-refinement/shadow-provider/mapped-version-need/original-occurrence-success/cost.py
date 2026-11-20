"""Inventory the complete project import cones as selected by the Lean compiler."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
parser=argparse.ArgumentParser(description=__doc__)
for k in ("product","sdk","compiled","out"): parser.add_argument("--"+k,type=Path,required=True)
a=parser.parse_args()
prod=a.product.resolve()/"lean"
work=a.compiled.resolve()
lib=prod/".lake/build/lib/lean"
sdk=a.sdk.resolve()
env={"PATH":os.environ["PATH"],"HOME":os.environ["HOME"],"LEAN_PATH":os.pathsep.join(map(str,(work,lib,prod/".lake/packages/Cli/.lake/build/lib/lean")))}
inventory={}
edges={}
def collect(name):
    if name in edges: return
    f=Path(*name.split(".")).with_suffix(".lean")
    source=work/f if (work/f).is_file() else prod/f
    lines=source.read_bytes().splitlines()
    inventory[name]=dict(kind="research" if source.is_relative_to(work) else "production",physical=len(lines),nonblank=sum(bool(x.strip()) for x in lines),sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    edges[name]=[]
    for line in subprocess.check_output([sdk/"lean","--deps",source],cwd=work,env=env,text=True).splitlines():
        obj=Path(line)
        for root in (work,lib):
            if obj.is_relative_to(root):
                dep=".".join(obj.relative_to(root).with_suffix("").parts)
                edges[name].append(dep)
                collect(dep)
                break
def closure(name):
    seen=set()
    def visit(k):
        if k not in seen:
            seen.add(k)
            for d in edges[k]: visit(d)
    visit(name)
    return {s:[len(rows),sum(r["physical"] for r in rows),sum(r["nonblank"] for r in rows)] for s in ["production","research","total"] for rows in [[inventory[k] for k in seen if s=="total" or inventory[k]["kind"]==s]]}
roots=["Patchelf.Main","Patchelf.Elf.NeededSpelling","OccurrenceCertified","CertifiedOccurrenceMain","EarlierSelected","PublicSwap","QualifiedSwap","QualifiedWrite"]
for root in roots:collect(root)
summary={root:closure(root) for root in roots}
a.out.write_text(json.dumps({"summary":summary,"modules":inventory,"projectImports":edges},indent=2)+"\n")
print(json.dumps(summary,indent=2))
