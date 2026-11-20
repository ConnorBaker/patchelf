"""Cold-build the old and new callers in one Lean environment; report actual source closures."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

p = argparse.ArgumentParser(description=__doc__)
for option in ("lean", "repo", "out"):
    p.add_argument("--" + option, type=Path, required=True)
a = p.parse_args()
root = Path(__file__).resolve().parent
old = root.parent / "needed-substitution"
out = a.out.resolve()
lean = a.lean.resolve()
subprocess.run([sys.executable, old/"build.py", "--lean", lean, "--repo", a.repo, "--out", out], check=True)
records = json.loads((out/"build.json").read_text())
expected = json.loads((old/"build.json").read_text())
modules = records["modules"]
assert all(modules[k]["source_sha256"] == v["source_sha256"] for k, v in expected["modules"].items())
env = {k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"] = str(out/"imports")
sdk = [str(lean), "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
sources = out/"src"
sha = lambda data: hashlib.sha256(data).hexdigest()

def check(*args):
    r = subprocess.run([*sdk,*args], cwd=sources, env=env, capture_output=True, text=True)
    if r.returncode or "warning:" in r.stdout+r.stderr:
        raise RuntimeError(r.stdout+r.stderr)
    return r.stdout

# The historical builder leaves the actual audit script it used for the CLI.
audit_template = (sources/"Audit.lean").read_text()
assert audit_template.count("StoredNeededMain") == 2
seen = set()
def compile_module(name):
    if name in seen:
        return
    src = sources/Path(*name.split(".")).with_suffix(".lean")
    if name not in modules:
        src.write_bytes((root/src.name).read_bytes())
    data = src.read_bytes()
    dependencies = [m for words in re.findall(r"^(?:public )?import (.+)$", data.decode(), re.M) for m in words.split()]
    for dep in dependencies:
        if (root/(dep+".lean")).is_file() or dep in modules:
            compile_module(dep)
    if name not in modules:
        dest = out/"imports"/(name+".olean")
        check("-o",str(dest),src.name)
        (sources/"Audit.lean").write_text(audit_template.replace("StoredNeededMain",name))
        log = check("Audit.lean")
        axioms = {v.strip() for group in re.findall(r"depends on axioms: \[([^]]*)\]",log) for v in group.split(",")}
        assert "OWNED " in log and axioms <= {"Classical.choice","propext","Quot.sound"}
        modules[name] = dict(source_sha256=sha(data),artifact_sha256=sha(dest.read_bytes()),
                             physical=len(data.splitlines()),nonblank=sum(bool(x.strip()) for x in data.splitlines()),
                             owned=log.count("OWNED "),axioms=sorted(axioms))
    seen.add(name)

compile_module("NeededUsefulMain")
records["actual_successor_closure"] = sorted(seen)
records["closure_lines"] = {k:sum(modules[m][k] for m in seen) for k in ("physical","nonblank")}
(out/"successor-build.json").write_text(json.dumps(records,indent=2)+"\n")
print(out/"successor-build.json")
