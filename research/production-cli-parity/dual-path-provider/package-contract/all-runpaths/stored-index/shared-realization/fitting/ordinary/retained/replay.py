"""Reconstruct the original 9459 proof sources, then compile against the selected 027b graph."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=here, text=True).strip())
mode = repo / "research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source"
prior = mode / "ordinary-choice/typed-first-9459"
shared = mode / "public/shared-modes"
product = "027bebb8545be85dd5e7c0b4a9b3732ae0ca28e6"
sha = lambda data: hashlib.sha256(data).hexdigest()
read = lambda p: json.load(gzip.open(p))
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--sdk", required=True, type=Path, help="Lean 4.29.1 bin directory")
p.add_argument("--lower", required=True, type=Path, help="authenticated flat 027b product and Cli prefix")
p.add_argument("--stage", type=Path, help="leave this replay in the named build directory")
p.add_argument("--historical-limits", action="store_true",help="reproduce the earlier research limits and linter settings")
p.add_argument("--fitting",type=Path,help="verified ordinary fitting research interface prefix")
p.add_argument("--file", type=Path, help="original Elf file")
p.add_argument("--request", default="$ORIGIN/../lib")
a = p.parse_args()
sdk, lower = a.sdk.resolve(), a.lower.resolve()
env = os.environ.copy()
env["PATH"] = str(sdk) + ":" + env["PATH"]
g = read(prior/"sources.json.gz")
sources = read(shared/"parent-research-sources.json.gz")
for folder in [shared/"source", prior/"source"]:
    sources.update({f.stem:f.read_text() for f in folder.glob("*.lean")})
replaced = {
    "Patchelf.Elf.ClassDynamicReadback": "Patchelf.Elf.SourceInsertion.RowDecoder",
    "Patchelf.Elf.ClassViewFrame": "Patchelf.Elf.SourceInsertion.Frame",
    "Relocations": "Patchelf.Elf.SourceInsertion.Relocations",
}
order = {}
def need(m):
    if m in order or m in replaced: return
    for x in g[m]["direct"]: need(x)
    if g[m]["category"] == "research": order[m] = g[m]

need("ModeChecked")
def compile(d):
    d.mkdir(exist_ok=True)
    if any(d.iterdir()): raise ValueError("use a fresh stage so no existing compiler artifacts are overwritten")
    env["LEAN_PATH"] = str(d) + ":" + str(lower)
    for branch in ("Patchelf","Cli"):
        for f in (lower/branch).rglob("*"):
            if f.is_file():
                target=d/f.relative_to(lower)
                target.parent.mkdir(exist_ok=True,parents=True)
                if not target.exists(): target.symlink_to(f)
    for n,r in order.items():
        raw = sources[n].encode()
        assert sha(raw) == r["sourceSha"], n
        f = d/Path(*n.split(".")).with_suffix(".lean")
        f.parent.mkdir(exist_ok=True,parents=True)
        text = raw.decode()
        for old,new in replaced.items():
            text = text.replace("import "+old+"\n","import "+new+"\n")
        text = text.replace("DynamicRows.decode_rows","CompactProof.decode_rows")
        f.write_text(text)
    if (here/"reuse.patch").is_file():
        subprocess.run(["patch", "-s", "-p1", "-i", here/"reuse.patch"], cwd=d, check=True)
    if not a.historical_limits:
        for n in order:
            f=d/Path(*n.split(".")).with_suffix(".lean")
            s=re.sub(r"^set_option (maxRecDepth|maxHeartbeats|linter\.[A-Za-z0-9_]*) .*\n","",f.read_text(),flags=re.MULTILINE)
            f.write_text(s)
        subprocess.run(["patch","-s","-p1","-i",here/"default.patch"],cwd=d,check=True)
    shutil.copy(here/"RetainedProbe.lean",d/"RetainedProbe.lean")
    def build(n):
        f = d/Path(*n.split(".")).with_suffix(".lean")
        cp = subprocess.run([sdk/"lean","--root="+str(d),"-DwarningAsError=true","-o",f.with_suffix(".olean"),f],
                            env=env,cwd=d,capture_output=True)
        (d/(n+".log")).write_bytes(cp.stdout+cp.stderr)
        if cp.returncode: raise RuntimeError(f"{n}\n"+(cp.stdout+cp.stderr).decode())
    done = set()
    while len(done) < len(order):
        ready=[n for n,r in order.items() if n not in done and all(m not in order or m in done for m in r["direct"])]
        with ThreadPoolExecutor(5) as workers: list(workers.map(build,ready))
        done.update(ready)
    build("RetainedProbe")
    subprocess.run([sdk/"leanchecker","ModeChecked"], cwd=d,env=env,check=True)
    if a.fitting:
        env["LEAN_PATH"] += ":" + str(a.fitting.resolve())
        for n in ("OrdinaryFitFields","OrdinaryRetained","VerifyRetained"):
            shutil.copy(here/(n+".lean"),d/(n+".lean")); build(n)
            subprocess.run([sdk/"leanchecker",n],cwd=d,env=env,check=True)
        graph=d/"actual-bindings.json.gz"
        subprocess.run([sys.executable,"-B",here/"bindings.py",sdk,graph,
                        "--prefix",d,"--prefix",a.fitting,"--prefix",lower,
                        "ModeChecked","OrdinaryFitFields","OrdinaryRetained","VerifyRetained","RetainedProbe"],check=True)
        expected=here/("bindings-historical-limits.json.gz" if a.historical_limits else "bindings.json.gz")
        assert read(graph)==read(expected),"the source, compiler interface or import graph differs from the recorded run"
    if a.file:
        subprocess.run([sdk/"lean","--run","RetainedProbe.lean",a.file.resolve(),a.request],cwd=d,env=env,check=True)
if a.stage: compile(a.stage.resolve())
else:
    with tempfile.TemporaryDirectory(prefix="retained-027b-") as tmp: compile(Path(tmp))
