"""Rebuild or recheck just the 43-module forced-role certifier on Lean 4.29.1."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ["repo", "sdk", "work"]:
    parser.add_argument("--" + name, type=Path, required=True)
parser.add_argument("--inherited", type=Path, help="verified prior library for the 36 unchanged modules")
parser.add_argument("--verify", type=Path, help="check all existing candidate modules without rebuilding")
parser.add_argument("--installed", nargs=2, type=Path, metavar=("NIX", "LIBNIXSTORE"))
args = parser.parse_args()
packet = Path(__file__).resolve().parent
manifest = json.loads(gzip.decompress((packet / "manifest.json.gz").read_bytes()))
src = args.work.resolve() / "src"
src.mkdir(parents=True, exist_ok=False)
lib = args.verify.resolve() if args.verify else args.work.resolve() / "lib"
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(args.sdk.resolve() / "bin") + ":" + os.environ["PATH"])
lean = args.sdk.resolve() / "bin/lean"
def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
for k, h in {k: h for m in manifest.values() for k, h in m["sdk"].items()}.items():
    assert digest(args.sdk / k) == h
done = set()
def build(n):
    if n in done:
        return
    m = manifest[n]
    for k in m["deps"]:
        build(k)
    f = Path(*n.split(".")).with_suffix(".lean")
    t, p = m["route"]
    raw = (packet / p).read_bytes() if t == "packet" else subprocess.check_output(["git", "-C", args.repo, "show", t + ":" + p])
    assert hashlib.sha256(raw).hexdigest() == m["source"]
    if not args.verify:
        s = src / f
        s.parent.mkdir(exist_ok=True, parents=True)
        s.write_bytes(raw)
        o = (lib / f).with_suffix(".olean")
        o.parent.mkdir(parents=True, exist_ok=True)
        if args.inherited and not m["fresh"]:
            for ext in m["facets"]:
                o.with_suffix(ext).symlink_to((args.inherited.resolve() / f).with_suffix(ext))
        else:
            spec = []
            if m["setup"]:
                setup = src / (n + ".setup.json")
                setup.write_text(json.dumps(dict(name=n,package="patchelf",isModule=True,importArts={},plugins=[],dynlibs=[],options={})))
                spec = ["--setup", setup]
            subprocess.run([lean,*spec,"-DwarningAsError=true","-o",o,f],cwd=src,env=env,check=True)
    for ext, h in m["facets"].items():
        assert digest((lib / f).with_suffix(ext)) == h, (n,ext)
    done.add(n)
build("ForceRoleJudge")
assert len(done) == len(manifest)
for n in ["Compare","RowCases"]:
    (src / (n+".lean")).write_bytes((packet / (n+".lean")).read_bytes())
env["LEAN_PATH"] = str(lib) + os.pathsep + str(src)
subprocess.run([lean,"-DwarningAsError=true","-o","Compare.olean","Compare.lean"],cwd=src,env=env,check=True)
for n in ["Compare","ForceRoleJudge"]:
    subprocess.run([args.sdk.resolve()/"bin/leanchecker",n],cwd=src,env=env,check=True)
out=subprocess.check_output([lean,"--run","RowCases.lean",*(args.installed or [])],cwd=src,env=env)
lines=out.splitlines()
want=json.loads((packet/"cases.json").read_text())
assert [s.decode() for s in lines[:8]]==want["controls"]
if args.installed:
    assert [[len(s),hashlib.sha256(s).hexdigest()] for s in lines[8:]]==list(want["installed"].values())
print("PASS",len(done),"bound modules and",len(lines),"ordered observations")
