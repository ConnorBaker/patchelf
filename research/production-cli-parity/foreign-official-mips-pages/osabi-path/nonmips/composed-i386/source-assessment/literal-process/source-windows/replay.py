"""Fresh source reverse on hash-bound shared stage and outer proof donors."""
import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from graph import graph, sha

a = argparse.ArgumentParser()
for arg in ("repo","sdk","selected","model","outer"):
    a.add_argument("--"+arg, type=Path, required=True)
opts = a.parse_args()
here = Path(__file__).resolve().parent
ledger = json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()))
own = "QueryTrace OSMeaning OSCompare WindowCache SourcePayload I386Publish I386Process PublicationResources GuardCases".split()
# The old outer copy retained public oleans but omitted generated private data facets.
rebind = ["LiteralDashMode","AbiLiteralChars","ArgSyntax","OperandLaw"]
os.environ["PATH"] = str(opts.sdk.resolve()/"bin")+os.pathsep+os.environ["PATH"]
tiers = [t.resolve() for t in (opts.outer,opts.model,opts.selected)]
for m,row in ledger.items():
    if m in own:
        continue
    rel = Path(*m.split("."))
    base = next(t for t in tiers if (t/rel.with_suffix(".olean")).is_file())
    assert sha(base/rel.with_suffix(".lean"))==row["source"] and sha(base/rel.with_suffix(".olean"))==row["olean"], m
with tempfile.TemporaryDirectory() as td:
    dst = Path(td)
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str,[dst,*tiers]))
    os.environ["I386_INPUT"] = str(dst/"source.elf")
    os.environ["I386_DEST"] = str(dst/"published")
    Path(os.environ["I386_INPUT"]).write_bytes(subprocess.check_output(["git","-C",str(opts.repo.resolve()),"show",
        "2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"]))
    assert sha(Path(os.environ["I386_INPUT"])) == "abdb6ce248db3287480d717f258fa270b4d3c4bf46754e0b2fa9a69c4f760f70"
    for name in rebind+own:
        file = name+".lean"
        shutil.copy2((tiers[0] if name in rebind else here)/file,dst/file)
        assert sha(dst/file)==ledger[name]["source"],name
        log = subprocess.check_output(["lean","-s","131072","-DwarningAsError=true","-o",name+".olean",file],
                                      cwd=dst, text=True)
        assert sha(dst/(name+".olean"))==ledger[name]["olean"],name
        if name=="GuardCases":
            assert log==(here/"cases.log").read_text()
    actual = graph(["GuardCases"])
    assert actual==ledger, sorted(k for k in actual.keys() | ledger.keys() if actual.get(k)!=ledger.get(k))
    for m in ("PublicationResources","I386Process"):
        subprocess.run(["leanchecker",m],cwd=dst,check=True)
    print(f"Verified {len(actual)} bound modules, two kernels and all public controls")
