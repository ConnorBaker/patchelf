"""Targeted actual StoredRunpath replay; requires the canonical reconstructed B imports."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path

p = argparse.ArgumentParser()
for name in ("lean", "imports", "fixtures", "caps", "reference", "out"):
    p.add_argument("--" + name, type=Path, required=True)
p.add_argument("--provider-cwd", type=Path)
a = p.parse_args()
a.out.mkdir(exist_ok=False)
here = Path(__file__).resolve().parent
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(a.imports.resolve())}
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
cases = [a.fixtures / c / "source" for c in ("1540-input", "1541-input")]
before = {str(f): sha(f) for f in cases}

def lean(label, source, args):
    r = subprocess.run([str(a.lean), "-j1", "-DwarningAsError=true", "--run",
                        str(here / source), *map(str, args)], env=env,
                       capture_output=True, text=True, timeout=120)
    (a.out / (label + ".log")).write_text(r.stdout + r.stderr)
    assert r.returncode == 0, (label, r.stderr)
    return r.stdout

first = lean("first", "Writer.lean", [a.out / "first", *cases])
assert all(line.split("\t")[1:] == ["ok", "ok", "ok"] for line in first.splitlines())
sets = [a.out / "first" / f.parent.name / "set" for f in cases]
second = lean("second", "Writer.lean", [a.out / "second", *sets])
assert all(line.split("\t")[2:] == ["error inconsistent dynamic string-table link", "ok"]
           for line in second.splitlines())
caps = lean("caps", "Writer.lean", [a.out / "caps", *[a.caps / str(n) / "input" for n in (1554, 1555, 1556, 1703)]])
assert caps.splitlines()[0].split("\t")[2] == "error inconsistent dynamic string-table link"
assert all(line.split("\t")[1:] == ["ok", "ok", "ok"] for line in caps.splitlines()[1:])
removed = [a.out / "second" / f.parent.name / "remove" for f in cases]
lean("observe", "Probe.lean", [a.reference, *cases, *sets, *removed])
native = {}
if a.provider_cwd:
    for f in [*cases, *sets, *removed]:
        if f in sets + removed:
            f.chmod(0o755)
        rows = []
        for eager in (False, True):
            e = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
            if eager:
                e["LD_BIND_NOW"] = "1"
            r = subprocess.run([str(f.resolve()), "--version"], cwd=a.provider_cwd, env=e,
                               capture_output=True, text=True, timeout=15)
            assert r.returncode == 0, (f, r.stderr)
            rows.append([eager, r.returncode, r.stdout, r.stderr])
        native[str(f)] = {"sha256": sha(f), "runs": rows}
assert before == {str(f): sha(f) for f in cases}
(a.out / "native.json").write_text(json.dumps(native, indent=2) + "\n")
print("first set, exact repeat refusal, min-pool NUL boundary, and reopened removal PASS")
