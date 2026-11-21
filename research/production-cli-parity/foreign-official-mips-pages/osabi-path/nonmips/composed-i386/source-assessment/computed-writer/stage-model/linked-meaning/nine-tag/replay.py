"""Rebuild the two product leaves and every research module from source, then test actual Main."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo", type=Path, required=True)
parser.add_argument("--lower", type=Path, required=True, help="Verified 105 lower product sources and Lean 4.29.1 facets, namespaced layout")
parser.add_argument("--sdk", type=Path, required=True)
args = parser.parse_args()
sdk, lower, repo = (p.resolve() for p in (args.sdk, args.lower, args.repo))
upper = {"Patchelf/CLI/Flags", "Patchelf/Main"}
product = "dba9118e73819f7fdd221570b65a2ef51328ec3c"
records = json.loads(gzip.decompress((here/"new-ledger.json.gz").read_bytes()))
routes = json.loads((here/"routes.json").read_text())

def git(route):
    return subprocess.check_output(["git", "-C", repo, "show", route])

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="i386-nine-") as tmp:
    root = Path(tmp)
    dst = root/"lean"
    dst.mkdir()
    env = dict(os.environ, PATH=f"{sdk}/bin:{os.environ['PATH']}", LEAN_PATH=str(dst))
    def call(cmd):
        return subprocess.run(cmd, check=True, env=env, cwd=dst, capture_output=True, text=True)
    pending = set()
    for m, rec in records.items():
        src = dst/(m+".lean")
        src.parent.mkdir(parents=True, exist_ok=True)
        if m in upper or m in routes:
            pending.add(m)
            if m in upper:
                data = git(product+":lean/"+m+".lean")
            elif "git" in routes[m]:
                data = git(routes[m]["git"])
            else:
                data = (here/"source"/routes[m]["local"]).read_bytes()
            src.write_bytes(data)
        else:
            assert m.startswith(("Patchelf/", "Cli/")), m
            for f in (lower/m).parent.glob(Path(m).name+".*"):
                (src.parent/f.name).symlink_to(f)
            assert sha(dst/(m+".olean")) == rec["olean"], m
        assert sha(src) == rec["source"], m
    (root/"version").write_bytes(git(product+":version"))
    def build(m):
        p = call(["lean","-DwarningAsError=true","-o",m+".olean",m+".lean"])
        assert sha(dst/(m+".olean")) == records[m]["olean"], (m,p.stdout)
    with ThreadPoolExecutor(max_workers=5) as executor:
        while pending:
            ready = sorted(m for m in pending if not pending.intersection(records[m]["direct"]))
            assert ready, pending
            list(executor.map(build, ready))
            pending.difference_update(ready)
    for m,r in records.items():
        deps = call(["lean", "--deps", m+".lean"]).stdout.splitlines()
        actual = {str(Path(p).relative_to(dst).with_suffix("")):sha(Path(p)) for p in deps if Path(p).is_relative_to(dst)}
        assert actual == r["direct"], m
    for m in ("FinishNames", "NormalNames"):
        print(call(["leanchecker",m]).stdout.strip())
    (dst/"package").write_bytes(git("2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"))
    for script in ("controls.py","alias_source.py"):
        shutil.copy(here/script,dst/script)
    call(["python3","controls.py"])
    assert json.loads((dst/"command.json").read_text()) == json.loads((here/"command.json").read_text())
    observations = call(["lean","--run","Cases.lean","package","optional","bad-index","alias7","alias8"]).stdout
    assert observations == (here/"matrix.log").read_text()
    print("Verified",len(records),"module bindings, two kernel roots, ten grouped commands and four whole-output matches.")
