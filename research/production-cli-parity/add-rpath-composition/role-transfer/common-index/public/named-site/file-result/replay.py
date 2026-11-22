"""Verify the 8d616f014 ADD file action against the named-site core build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parent.parent
RESEARCH = next(p for p in HERE.parents if p.name == "research")
WIRE = next(RESEARCH.rglob("source-schedule/original-dispatch/source-wire/replay.py"))
HIST = next(RESEARCH.rglob("source-schedule/stored-preparation/replay.py"))
TYPED = HERE.parent / "original-validation"
FRESH = PUBLIC / "fresh-roles"
OLD = ["Versions", "VirtualRecord", "ObjectSupport", "Objects", "OriginalResources"]
NEW = ["SelectorKeys", "PublicBytes", "Accepted", "Prepare", "Earlier", "Ordinary", "Compact", "FileResult"]

def digest(data):
    return hashlib.sha256(data).hexdigest()

def ledger(path):
    with gzip.open(path) as f:
        return json.load(f)

def generated(name):
    get = runpy.run_path(str(HIST))["source"]
    source = get(name)
    if name == "VirtualRecord":
        return source.replace("import Payload", "import FreshAdd")
    if name == "Versions":
        return source.replace("import Bare", "import FreshAdd").replace(
            "[local instance] byteArrayLawfulBEq", "[local instance] ClassView.byteArrayLawfulBEq")
    if name == "ObjectSupport":
        a = source.index("abbrev ObjectKey")
        return source[:a] + source[source.index("theorem ", a):]
    return source

def run(sdk, product, work, fresh):
    front = runpy.run_path(str(FRESH / "replay.py"))
    seal = ledger(FRESH / "named.json.gz")
    assert digest((sdk/"lean").read_bytes()) == seal["sdk"]
    if fresh is None:
        fresh = work / "fresh"
        fresh.mkdir()
        assert front["verify"](sdk, product, fresh, True) == seal
    upper = work/"upper"
    upper.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[upper,fresh,product])),
               PATH=str(sdk)+os.pathsep+os.environ["PATH"])
    for key in ["LD_PRELOAD","LD_AUDIT","LD_LIBRARY_PATH","PATCHELF_DEBUG"]:
        env.pop(key,None)
    def call(*args,cwd=upper,check=True):
        return subprocess.run(args,cwd=cwd,env=env,check=check,text=True,capture_output=True)
    roots = [upper,fresh,product]
    def direct(file):
        imports = call(sdk/"lean","--deps",file).stdout.splitlines()
        return sorted({".".join(Path(p).relative_to(root).with_suffix("").parts) for p in imports
                       for root in roots if Path(p).is_relative_to(root)})
    graph = ledger(HERE.parent/"bindings.json.gz")["roster"] | seal["modules"]
    def cone(*entry):
        seen = set()
        def visit(module):
            if module not in seen:
                seen.add(module)
                for child in graph[module]["direct"]:
                    visit(child)
        for module in entry:
            visit(module)
        return sorted(seen)
    def verify(n):
        row = graph[n]
        path = Path(n.replace(".","/")+".lean")
        f = next(root/path for root in roots if (root/path).is_file())
        assert digest(f.read_bytes()) == row["source"] and direct(f) == sorted(row["direct"]), n
        for ext,h in row["facets"].items():
            assert digest(f.with_suffix(ext).read_bytes()) == h,(n,ext)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(verify,cone("Patchelf.Main","FreshAdd")))
    wire = runpy.run_path(str(WIRE))
    wire["materialize"](upper)
    call("patch","-s","-p1","-i",TYPED/"projected.patch")
    shutil.copyfile(TYPED/"NamedValidation.lean",upper/"NamedValidation.lean")
    order = wire["ORDER"]+["NamedValidation"]+OLD+NEW
    for n in OLD:
        (upper/(n+".lean")).write_text(generated(n))
    for n in NEW+["FileCase","Probe"]:
        shutil.copyfile(HERE/(n+".lean"),upper/(n+".lean"))
    added={}
    for n in order:
        f=upper/(n+".lean")
        raw=f.read_bytes()
        assert b"set_option maxHeartbeats" not in raw
        call(sdk/"lean","-DwarningAsError=true","-o",n+".olean",f.name)
        added[n] = {"source":digest(raw),"physical":len(raw.splitlines()),"direct":direct(f),
                    "facets":{".olean":digest(f.with_suffix(".olean").read_bytes())},
                    "compiled":f.with_suffix(".olean").stat().st_size}
    graph.update(added)
    call(sdk/"leanchecker","--fresh","FileResult")
    (upper/"Both.lean").write_text("import Patchelf.Main\nimport FileResult\n")
    call(sdk/"lean","-DwarningAsError=true","Both.lean")
    (upper/"Audit.lean").write_text("import FileResult\nimport Lean\nopen Lean Elab Command\nrun_elab do\n"
        "  let e ← getEnv\n  let mut c := 0\n  for (n,_) in e.constants.toList do\n"
        "    let some i := e.getModuleIdxFor? n | continue\n"
        "    if ["+",".join("`"+n for n in order)+"].contains e.header.moduleNames[i]! then\n"
        "      let ax ← Lean.collectAxioms n\n      unless ax.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!\"{n} {ax}\"\n"
        "      c := c+1\n  logInfo m!\"standard {c}\"\n")
    audit=call(sdk/"lean","-DwarningAsError=true","Audit.lean").stdout.strip()
    b=work/"cases"
    front["fixtures"](b)
    raw=(b/"common").read_bytes()
    table=struct.unpack_from("<Q",raw,40)[0]
    def field(n,off,fmt,value,expected):
        data=bytearray(raw)
        assert struct.unpack_from(fmt,data,off)[0]==expected
        struct.pack_into(fmt,data,off,value)
        (b/n).write_bytes(data)
    field("def-mark",table+12*64+4,"<I",0x6ffffffd,1)
    field("overlap",table+12*64+32,"<Q",46,45)
    field("arch",18,"<H",439,183)
    cases=["common","aligned","alias1","alias0","def-mark","overlap","arch","separate","missing","partial","full","rpath"]
    def runCases(n):
        return call(sdk/"lean","-DwarningAsError=true","--run",upper/(n+".lean"),*cases,cwd=b).stdout.splitlines()
    qualified=runCases("FileCase")
    diagnostics=runCases("Probe")
    evidence={}
    (upper/"Run.lean").write_text("import Patchelf.Main\n")
    for n in cases:
        dest=b/(n+".terminal")
        dest.write_bytes(b"sentinel")
        stamp=dest.stat().st_mtime_ns
        src=digest((b/n).read_bytes())
        cli=call(sdk/"lean","--run",upper/"Run.lean","--add-rpath","x","--output",dest.name,n,cwd=b,check=False)
        out=dest.read_bytes()
        assert src == digest((b/n).read_bytes())
        proof=b/(n+".offered")
        if proof.exists():
            assert cli.returncode==0 and proof.read_bytes()==out
        if cli.returncode:
            assert stamp==dest.stat().st_mtime_ns and out==b"sentinel"
        evidence[n]={"source":src,"derived":digest(proof.read_bytes()) if proof.exists() else None,
                     "cli":[cli.returncode,cli.stdout,cli.stderr],"actual":digest(out),"unchangedStamp":stamp==dest.stat().st_mtime_ns}
    assert (b/"common.terminal").read_bytes()==(b/"out54").read_bytes()
    def cost(*roots):
        hit=cone(*roots)
        return [len(hit),sum(graph[n]["physical"] for n in hit),sum(len(graph[n]["direct"]) for n in hit)]
    costs={n:cost(n) for n in ["Patchelf.Main","FreshAdd","NamedValidation","Prepare","Ordinary","FileResult"]}
    costs["Main+fresh+named validity"]=cost("Patchelf.Main","FreshAdd","NamedValidation")
    costs["Main+FileResult"]=cost("Patchelf.Main","FileResult")
    return dict(product=seal["product"],sdk=seal["sdk"],graph=added,audit=audit,cost=costs,cases=evidence,
                qualification=qualified,diagnostics=diagnostics)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path)
    p.add_argument("product",type=Path,help="Authenticated flat 8d616f014 Main source and facets")
    p.add_argument("--fresh",type=Path,help="Optional independently attested 433783ea0 named FreshAdd prefix")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="add-public-result-") as td:
        audited=run(a.sdk.resolve(),a.product.resolve(),Path(td),a.fresh.resolve() if a.fresh else None)
        assert audited==ledger(HERE/"verified.json.gz")
        print(json.dumps(audited["cost"],indent=2))
