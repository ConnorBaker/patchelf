"""Compare transitive production bindings for the selected research declarations."""
import hashlib
import json
from pathlib import Path
import re
import sys

old, new, source, output = (Path(s).resolve() for s in sys.argv[1:])
pins = json.loads((source / "selected.json").read_text())
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def setups(root):
    items = (json.loads(p.read_text()) for p in (root / ".lake/build/ir").rglob("*.setup.json"))
    return {i["name"]:i for i in items if i["name"].startswith("Patchelf")}

old_inputs, new_inputs = setups(old), setups(new)
def hashes(root, mod):
    rel = mod.replace(".", "/")
    return (sha(root/(rel+".lean")), sha(root/(".lake/build/lib/lean/"+rel+".olean")))

different = {k for k in new_inputs if k not in old_inputs or hashes(old,k) != hashes(new,k)}
def ancestors(mod, inputs):
    return {mod, *(m for m in inputs[mod]["importArts"] if m in inputs)}
def leaves(mod):
    directs = set(re.findall(r'^import (Patchelf[.\w]*)\b',(source/'src'/(mod+'.lean')).read_text(),re.M))
    for m in pins[mod]["requires"]:
        directs.update(leaves(m))
    return directs
witnesses={}
for m in pins:
    roots=leaves(m)
    before=set.union(*(ancestors(r,old_inputs) for r in roots))
    after=set.union(*(ancestors(r,new_inputs) for r in roots))
    witnesses[m]={"directOrInheritedResearchProductionRoots": sorted(roots),
                  "changedAncestors": sorted((before&after)&different),
                  "addedAncestors":sorted(after-before),"removedAncestors":sorted(before-after)}
    assert "Patchelf.Elf.ClassView" in witnesses[m]["changedAncestors"]
output.write_text(json.dumps({"changedProduction":sorted(different),"research":witnesses},indent=2)+"\n")
