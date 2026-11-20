"""Construct the ordinary source applicability evidence on the same seven input tuples."""
import argparse, concurrent.futures, hashlib, json, os, subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for key in ("lake","mathlib","imports","cases"):
    p.add_argument("--"+key, type=Path, required=True)
a = p.parse_args()
here = Path(__file__).resolve().parent
record = json.loads((here.parent.parent/"packaging-optional-role/source-witness/controls.json").read_text())
sources = {hashlib.sha256(f.read_bytes()).hexdigest(): f.resolve() for f in a.cases.glob("*/source")}
env = {k:os.environ[k] for k in ("HOME","PATH","LANG","LC_ALL","TMPDIR") if k in os.environ}
env["LEAN_PATH"] = str(a.imports.resolve())

def run(r):
    src=sources[r["source"]]
    result=subprocess.run([a.lake.resolve(),"env","lean","--run",here/"NormalSourceWitness.lean",
                           r["branch"],src,r["text"]],cwd=a.mathlib,env=env,text=True,capture_output=True,check=True)
    assert result.stdout.strip()==r["report"]
    assert hashlib.sha256(src.read_bytes()).hexdigest()==r["source"]
    return r
with concurrent.futures.ThreadPoolExecutor(2) as workers:
    print(json.dumps(list(workers.map(run,record)),indent=2))
