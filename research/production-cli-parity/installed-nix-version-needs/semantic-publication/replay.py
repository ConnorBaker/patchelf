"""Recheck the existing lower artifacts and compile both publication consumers."""
import argparse, gzip, hashlib, json, os, subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for flag in ("sdk-bin", "lower-lib", "work"):
    p.add_argument("--" + flag, required=True, type=Path)
a = p.parse_args()
here = Path(__file__).resolve().parent
bin_dir = a.sdk_bin.resolve()
lower = a.lower_lib.resolve()
work = a.work.resolve()
manifest = here / "lower-sources.json.gz"
receipt = json.loads((here / "receipt.json").read_text())
def digest(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(manifest) == receipt["lower_manifest"]
records = json.loads(gzip.decompress(manifest.read_bytes()))
seen = set()
def check(name):
    if name in seen:
        return
    seen.add(name)
    entry = records[name]
    path = lower / (name.replace(".", "/") + ".olean")
    assert digest(path) == entry["facets"][".olean"], name
    for dep, binding in entry["direct"].items():
        assert binding[".olean"] == records[dep]["facets"][".olean"], (name, dep)
        check(dep)
check("ModePublication")
assert len(seen) == receipt["lower_cone"][0]
work.mkdir(parents=True, exist_ok=False)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (work, lower))), PATH=str(bin_dir) + os.pathsep + os.environ["PATH"])
for n in ("SemanticPublish", "BothPhases"):
    f = here / (n + ".lean")
    assert digest(f) == receipt["files"][n]
    (work / f.name).write_bytes(f.read_bytes())
    subprocess.run([bin_dir / "lean", "-DwarningAsError=true", "-o", n + ".olean", f.name], env=env, cwd=work, check=True)
    assert digest(work / (n + ".olean")) == receipt["artifacts"][n]
subprocess.run([bin_dir / "leanchecker", "BothPhases"], env=env, cwd=work, check=True)
print(f"Verified {len(seen)} lower modules and two new proof consumers.")
