"""Check the 3785 experiment with its existing flat Flags prefix and pinned SDK bin."""
import argparse
import difflib
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path)
parser.add_argument("prefix", type=Path)
parser.add_argument("--comparison", action="store_true")
args = parser.parse_args()
sdk, prefix = args.sdk.resolve(), args.prefix.resolve()
receipt = json.loads((here/"results.json").read_text())
digest = lambda b: hashlib.sha256(b).hexdigest()
ledger = here.parent/"native-3785b44c4/main.json.gz"
assert digest(ledger.read_bytes()) == receipt["ledger"]
modules = json.loads(gzip.decompress(ledger.read_bytes()))["modules"]
needed = set()
def visit(name):
    if name in needed:
        return
    needed.add(name)
    for dep in modules[name]["direct"]:
        visit(dep)
visit("Patchelf.CLI.Flags")
assert len(needed) == 145 and sum(modules[n]["physical"] for n in needed) == 34295
for name in needed:
    p = prefix.joinpath(*name.split("."))
    record = modules[name]
    for ext, sha in {".lean": record["sourceSHA"], **record["facets"]}.items():
        assert digest(p.with_suffix(ext).read_bytes()) == sha, (name, ext)

flags = (prefix/"Patchelf/CLI/Flags.lean").read_text()
start = flags.index("def storedMode? ")
end = flags.index("def ordinaryPathInput ",start)
prior = flags[start:end]
compact = (here/"Compact.lean").read_text().split("namespace StoredCompact\n",1)[1].split("end StoredCompact",1)[0]
compact = (compact.replace("def storedMode ","def storedMode? ")
           .replace("(pathNameSource ", "(ClassView.pathNameSource ")
           .replace(":= checkElected ",":= ClassView.MappedPathSet.checkElected ")
           .replace("(chooseSet ","(ClassView.MappedPathSet.chooseSet "))
fresh = flags[:start] + compact.strip() + "\n\n" + flags[end:]
patch = "".join(difflib.unified_diff(flags.splitlines(True), fresh.splitlines(True),
                                    "a/lean/Patchelf/CLI/Flags.lean","b/lean/Patchelf/CLI/Flags.lean"))
assert patch == (here/"compact.patch").read_text()
assert digest(fresh.encode()) == receipt["patched_flags_sha256"]
ordinary = next(p for p in here.parents if p.name == "ordinary")
projection = ordinary/"publication/PublicationProjection.lean"
fixtures = ordinary/"coverage/pool-one-write/native-69805713e/fixtures"
control = runpy.run_path(str(here.parent.parent/"replay.py"))

with tempfile.TemporaryDirectory(prefix="stored-check-replay-") as temp:
    work = Path(temp)
    env = os.environ | {"PATH": str(sdk)+os.pathsep+os.environ["PATH"],
                        "LEAN_PATH": os.pathsep.join(map(str,(work,prefix)))}
    def run(command, **kwargs):
        return subprocess.run(command, cwd=work, env=env, check=True, **kwargs)
    names = ["PublicationProjection","SharedCheck","CheckedChoice","Compact","Equivalent","Policy"]
    if args.comparison:
        names += ["Choice", "Exact", "Alternatives", "OnlyElected"]
    for name in names:
        path = projection if name=="PublicationProjection" else here/(name+".lean")
        if not path.exists():
            path = here/"comparison"/(name+".lean")
        dest = work/(name+".lean")
        shutil.copyfile(path,dest)
        assert digest(dest.read_bytes()) == receipt["proofs"][name]["source"]
        run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",dest.name])
        assert digest((work/(name+".olean")).read_bytes()) == receipt["proofs"][name]["facet"]
    for name in ["SharedCheck","CheckedChoice","Equivalent","Policy"]+(["Exact"] if args.comparison else []):
        run([sdk/"leanchecker",name])
    run([sdk/"lean","-DwarningAsError=true",here/"Audit.lean"])
    original = gzip.decompress((fixtures/"zstd.gz").read_bytes())
    assert digest(original)==control["SOURCE"]
    src = control["with_os"](control["zero_comment"](original),43,1)
    dup = gzip.decompress((fixtures/"dup.gz").read_bytes())
    damaged = bytearray(src)
    sh = struct.unpack_from("<Q", src,40)[0]
    stride,n = struct.unpack_from("<HH",src,58)
    i = next(i for i in range(n) if struct.unpack_from("<I",src,sh+i*stride+4)[0]==6)
    struct.pack_into("<I",damaged,sh+i*stride+40,n+1)
    for name,data in {"src43":src,"trailer":src+b"recheck-trailer","dup":dup,"bad":damaged}.items():
        assert digest(data)==receipt["files"][name]
        (work/name).write_bytes(data)
    for file,request,expected in [("src43","$ORIGIN/../lib","published43"),("trailer","$ORIGIN/","trailer")]:
        run([sdk/"lean","-DwarningAsError=true","--run",here/"Return.lean",file,request,"result"])
        assert digest((work/"result").read_bytes())==receipt["files"][expected]
    r = run([sdk/"lean","-DwarningAsError=true","--run",here/"Refusals.lean","src43","bad","dup"],
            stdout=subprocess.PIPE,text=True)
    assert r.stdout == (here/"refusals.log").read_text()
    print(r.stdout,end="")
