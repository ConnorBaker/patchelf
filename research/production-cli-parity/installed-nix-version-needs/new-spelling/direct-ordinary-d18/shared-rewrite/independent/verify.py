"""Verify the comparison's historical bodies against the primary Git commit."""
from pathlib import Path
import gzip
import json
import re
import subprocess

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git","-C",str(here),"rev-parse","--show-toplevel"],text=True).strip())
base = here.parent.parent.relative_to(repo).as_posix()
origin = "2b6f0e409db61557b278bb45d577af2574318b71"

def blob(path):
    return subprocess.check_output(["git","-C",str(repo),"show",f"{origin}:{base}/{path}"])

archive = json.loads(gzip.decompress(blob("verification/unchanged-source.json.gz")))
def original(module):
    if module in archive:
        return archive[module]
    return blob(f"source/{module}.lean").decode()

def cut(text, first, following):
    return text[text.index(first):text.index(following,text.index(first))].strip()

shadow = (here.parent/"source/ValidatorComparison.lean").read_text()
def match(module, start, end, shadow_start, shadow_end, rename):
    before = cut(original(module),start,end)
    before = rename(before)
    after = cut(shadow,shadow_start,shadow_end)
    assert before == after,(module,start)

match("OriginalInputs","def fact","def okUnit","def fact","def originalValidation",lambda s:s)
match("ValidSlot","def originalValidation","end Patchelf.","def originalValidation","theorem pick_eq",lambda s:s)
match("DirectValidation","def checkOriginal","end DirectParser","def previousCheckOriginal","theorem check_eq",
      lambda s:re.sub(r"\b(fact|pick|originalValidation)\b",r"PriorFittingChecks.\1",s.replace("def checkOriginal","def previousCheckOriginal")))
match("D18FittingPublic","private def withDebug","end Patchelf.","private def previousDebug","open Elf Elf.ClassView",
      lambda s:s.replace("def direct (","def previousDirect (").replace("withDebug","previousDebug").replace("DirectParser.checkOriginal","DirectParser.previousCheckOriginal"))
match("D18FittingRun","def directRun","end Patchelf.","def previousRun","theorem direct_eq",
      lambda s:s.replace("def directRun ","def previousRun ").replace("← direct ","← previousDirect "))
print("Matched historical fact, pick, originalValidation, checkOriginal, withDebug, direct and directRun, including their complete bodies.")

graphs = json.loads(gzip.decompress((here/"graphs.json.gz").read_bytes()))
expected = {
    "primary":[(225,43229,39098,2148649),(229,43361,39220,2156551)],
    "first":[(220,42834,38729,2127952),(231,43371,39231,2156883)],
    "final":[(218,42830,38722,2128242),(229,43359,39217,2156785)]
}
for name, modules in graphs.items():
    for module, record in modules.items():
        for dependency, digest in record["imports"].items():
            assert modules[dependency]["artifact"] == digest, (name,module,dependency)
    for roots, counts in zip([["D18FittingRun"],["D18PublicCases","ValidSlot","ParseSlot"]],expected[name]):
        seen = set()
        work = roots.copy()
        while work:
            module = work.pop()
            if module not in seen:
                seen.add(module)
                work.extend(modules[module]["imports"])
        actual = (len(seen), *(sum(modules[m][f] for m in seen) for f in ["lines","nonblank","bytes"]))
        assert actual == counts, (name,roots,actual)
print("All pinned direct bindings and six all-import cost rows matched.")
