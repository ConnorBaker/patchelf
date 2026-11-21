"""Rebind both actual callers on hash-identified parent artifacts. No native build."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from graphlib import TopologicalSorter
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--prefix", type=Path, action="append", required=True, help="Exact source/VM parent tier; repeat for split tiers")
p.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 bin directory")
p.add_argument("--research", type=Path, required=True, help="Research Git worktree with the two parent packets")
args = p.parse_args()
home = Path(__file__).resolve().parent
sdk = args.sdk.resolve()
base = json.loads(gzip.decompress((home/"joint-old-ledger.gz").read_bytes()))
trial = json.loads(gzip.decompress((home/"joint-ledger.gz").read_bytes()))
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
source = home/"source"
role = "research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/role-transport"
mix = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/action/ordinary-path-set/mixed-publication/shipping/source-total/joint-source-4f"

def fetch(oid, path):
    return subprocess.check_output(["git","-C",args.research,"show",oid+":"+path])

with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    old, new, product = (tmp/x for x in ["old","new","product"])
    for d in [old,new,product]: d.mkdir()
    def run(d, *cmd):
        env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=str(d))
        return subprocess.check_output(cmd,cwd=d,env=env,text=True)
    def resolve(rel, key):
        for pfx in args.prefix:
            path = pfx/rel
            if path.exists() and sha(path) == key: return path.resolve()
        raise ValueError(f"Missing bound input {rel} with SHA256 {key}")
    for mod, rec in base.items():
        rel = Path(*mod.split("."))
        dst = old/rel; dst.parent.mkdir(parents=True,exist_ok=True)
        for suffix, field in [(".lean","source"),(".olean","artifact")]:
            f = resolve(rel.with_suffix(suffix),rec[field])
            shutil.copyfile(f,dst.with_suffix(suffix))
            if suffix==".olean":
                for extra in [".ir",".olean.private",".olean.server"]:
                    x = f.with_suffix(extra)
                    if x.exists(): shutil.copyfile(x,dst.with_suffix(extra))
    def edges(d,mod,rec):
        src = d/Path(*mod.split(".")).with_suffix(".lean")
        assert sha(src) == rec["source"],mod
        actual = {}
        for raw in run(d,sdk/"lean","--deps",src).splitlines():
            f=Path(raw)
            if f.is_relative_to(d):
                actual[".".join(f.relative_to(d).with_suffix("").parts)]=sha(f)
            else: assert f.resolve().is_relative_to(sdk.parent/"lib/lean"),f
        assert actual==rec["deps"],mod
    def kernel(d):
        shutil.copyfile(source/"Joint.lean",d/"Joint.lean")
        run(d,sdk/"lean","-DwarningAsError=true","-o","Joint.olean","Joint.lean")
        run(d,sdk/"leanchecker","Joint")
    for mod,rec in base.items(): edges(old,mod,rec)
    kernel(old)
    shutil.copytree(old,new,dirs_exist_ok=True)
    extra=source.glob("*.lean")
    for f in extra: shutil.copyfile(f,new/f.name)
    for f in source.glob("*.patch"): run(new,"patch",f.stem+".lean",f)
    for mod in TopologicalSorter({k:list(v["deps"]) for k,v in trial.items()}).static_order():
        edges(new,mod,trial[mod])
        path=Path(*mod.split("."))
        o=new/path.with_suffix(".olean")
        if not o.exists() or sha(o) != trial[mod]["artifact"]:
            run(new,sdk/"lean","-DwarningAsError=true","-o",path.with_suffix(".olean"),path.with_suffix(".lean"))
        assert sha(o)==trial[mod]["artifact"],mod
    kernel(new)
    # The installed proposal is checked as one changed production module with its own matching imports.
    shutil.copytree(old,product,dirs_exist_ok=True)
    f=product/"Patchelf/Elf/MappedRequirements.lean"
    run(product,"patch",f,home/"reader.patch")
    run(product,sdk/"lean","-DwarningAsError=true","-o",f.with_suffix(".olean"),f)
    shutil.copyfile(source/"Compatibility.lean",product/"Compatibility.lean")
    installed=(source/"Refinement.lean").read_text().replace("import Traverse","import Patchelf.Elf.MappedRequirements").replace("namespace Patchelf.Elf.MappedRequirements.Trial","namespace Patchelf.Elf.MappedRequirements").replace("end Patchelf.Elf.MappedRequirements.Trial","end Patchelf.Elf.MappedRequirements")
    (product/"Installed.lean").write_text(installed)
    for m in ["Compatibility","Installed"]:
        run(product,sdk/"lean","-DwarningAsError=true","-o",m+".olean",m+".lean")
        run(product,sdk/"leanchecker",m)
    for driver in ["Run","DebugControl"]:
        (new/(driver+".lean")).write_bytes(fetch("278fe13ba",role+"/source/"+driver+".lean"))
    (new/"QCases.lean").write_bytes(fetch("06ac6d324",mix+"/QCases.lean"))
    original=gzip.decompress(fetch("278fe13ba",role+"/cpp-cache.gz"))
    (new/"cpp-cache").write_bytes(original)
    alias=bytearray(original)
    for i,v in json.loads(fetch("278fe13ba",role+"/alias-edits.json")): alias[i]=v
    (new/"version-alias.so").write_bytes(alias)
    linux=gzip.decompress((home/"fixtures.gz").read_bytes())
    (new/"linux").write_bytes(linux)
    widths=json.loads((home/"widths.json").read_text())
    for name,rec in widths.items():
        f=new/name; data=bytearray(linux)
        for i,v in rec["edits"]: data[i]=v
        f.write_bytes(data); assert sha(f)==rec["hash"]
    for driver,files,log in [("QCases",["linux"]+["width"+str(n) for n in [63,64,65,255,256,257]],"mixed"),("Boundaries",["cpp-cache"],"boundary"),("Run",["cpp-cache","version-alias.so"],"mips"),("DebugControl",["cpp-cache"],"debug")]:
        assert run(new,sdk/"lean","-DwarningAsError=true","--run",driver+".lean",*files)==(home/(log+".log")).read_text(),driver
    print("Two joint kernels, bound reverse, three installed function equalities, refinement, four control logs passed")
