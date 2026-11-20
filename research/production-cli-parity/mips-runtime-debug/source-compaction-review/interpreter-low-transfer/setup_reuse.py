"""Validate the complete recorded compiler-input content for reused research ancestry."""
import hashlib
import json
import sys
from functools import lru_cache
from pathlib import Path

old,new,reverse,dest = map(Path,sys.argv[1:])
def setup(root):
    return {x["name"]:x for f in (root/".lake/build/ir").rglob("*.setup.json") for x in [json.loads(f.read_text())] if x["name"].startswith("Patchelf")}
@lru_cache(None)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
a,b=setup(old),setup(new)
def normalized(root, table, k):
    s=table[k]
    return {
        "source":digest(root/(k.replace(".","/")+".lean")),
        "artifact":digest(root/(".lake/build/lib/lean/"+k.replace(".","/")+".olean")),
        "configuration":{n:v for n,v in s.items() if n!="importArts"},
        "inputs":{m:[(Path(f).name,digest(Path(f))) for f in files] for m,files in s["importArts"].items()},
    }
roots=set()
cohort=[]
for m,r in json.loads(reverse.read_text())["research"].items():
    if not any(r[k] for k in ["changedAncestors","addedAncestors","removedAncestors"]):
        cohort.append(m)
        roots.update(r["directOrInheritedResearchProductionRoots"])
mods=set(roots)
for k in roots:
    mods.update(n for n in a[k]["importArts"] if n in a)
    mods.update(n for n in b[k]["importArts"] if n in b)
summaries={}
bindings=0
for k in sorted(mods):
    left,right=normalized(old,a,k),normalized(new,b,k)
    assert left==right,k
    bindings+=sum(map(len,right["inputs"].values()))
    summaries[k]=hashlib.sha256(json.dumps(right,sort_keys=True).encode()).hexdigest()
dest.write_text(json.dumps({"reused":sorted(cohort),"productionRoots":sorted(roots),"matches":summaries,"matchedCompilerInputPaths":bindings},indent=2)+"\n")
