"""Recheck the source-only growth prefix and the two public reductions on a 678 compiler prefix."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, gzip, hashlib, json, os, subprocess
p = Path(__file__).resolve().parent
repo = next(d for d in p.parents if (d / ".git").exists())
parser = argparse.ArgumentParser()
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--lib", type=Path, action="append", required=True)
parser.add_argument("--native", type=Path, help="the published 678 native for the two input/output and changed-operand controls")
parser.add_argument("--fixtures",type=Path,help="directory with the four previously retained original inputs and native outputs")
args = parser.parse_args()
sdk = args.sdk.resolve() / "bin"
pins = json.loads((p / "bindings.json").read_text())
result = json.loads((p / "results.json").read_text())
sha = lambda data: hashlib.sha256(data).hexdigest()
with TemporaryDirectory(prefix="mips-growth-room-") as td:
    d = Path(td)
    libs = [d, *(r.resolve() for r in args.lib)]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), PATH=str(sdk)+":"+os.environ["PATH"])
    def run(cmd, **kw):
        return subprocess.run(cmd, check=True, cwd=d, env=env, **kw)
    def blob(revision, path):
        return subprocess.check_output(["git","-C",repo,"show",revision+":"+path])
    leaves = ["Room","Scalar","RoomEffect","Splice","Arithmetic","DebugWord","DebugCase","Scrub","Forced","Case"]
    for n in [*(x for x in pins if x not in leaves),*leaves]:
        rel = Path(*n.split(".")).with_suffix(".lean")
        if n.startswith("Patchelf."):
            source = blob(result["revision"], "lean/"+str(rel))
        elif n == "Room":
            source = (repo/"research/production-cli-parity/path-insertion/Room.lean").read_bytes()
        else:
            source = (p/rel).read_bytes()
        assert sha(source) == pins[n]["source"], n
        # Keep base source in a separate directory so --deps elects the same compiled parents.
        f = (d/rel) if n in leaves else (d/"source"/rel)
        f.parent.mkdir(parents=True,exist_ok=True)
        f.write_bytes(source)
        name = rel.with_suffix(".olean")
        if n in leaves:
            run([sdk/"lean","-DwarningAsError=true","-o",name,f.name])
            run([sdk/"leanchecker",n])
        actual = next(r/name for r in libs if (r/name).is_file())
        assert sha(actual.read_bytes()) == pins[n]["artifact"], n
        edges = {}
        for line in run([sdk/"lean","--deps",f],capture_output=True,text=True).stdout.splitlines():
            dep = Path(line)
            if sdk.parent in dep.parents:
                continue
            root = next(r for r in libs if r in dep.parents)
            edges[".".join(dep.relative_to(root).with_suffix("").parts)] = sha(dep.read_bytes())
        assert edges == pins[n]["imports"], n
    if args.native or args.fixtures:
        if args.native:
            native = args.native.resolve()
            assert sha(native.read_bytes()) == result["native"]
        packed = blob("73ea49ca","research/production-cli-parity/mips-runtime-debug/selected-name-rights/fixtures/occupied-needed.elf.gz")
        occupied = gzip.decompress(packed)
        assert occupied[2008] == 1
        source_records, debug_records = [], []
        for layout in ("free","occupied"):
            src, out = d/(layout+"-needed.elf"), d/(layout+"-needed-True-set-after.out")
            src.write_bytes(occupied[:2008]+bytes([int(layout=="occupied")])+occupied[2009:])
            assert sha(src.read_bytes()) == result[src.name]["sha"]
            if args.native:
                run([native,"--force-rpath","--set-rpath","/nonexistent:$ORIGIN/libs","--output",out,src])
            else:
                assert src.read_bytes() == (args.fixtures/src.name).read_bytes()
                out.write_bytes((args.fixtures/out.name).read_bytes())
            assert sha(out.read_bytes()) == result[out.name]["sha"]
            source_records += run([sdk/"lean","--run","Case.lean",src,out],capture_output=True,text=True).stdout.splitlines()
            debug_records += run([sdk/"lean","--run","DebugCase.lean",src,out],capture_output=True,text=True).stdout.splitlines()
        assert source_records == result["sourceCase"] and debug_records == result["debugCase"]
    print("Verified",len(pins),"module bindings and",sum(len(r["imports"]) for r in pins.values()),"direct edges")
