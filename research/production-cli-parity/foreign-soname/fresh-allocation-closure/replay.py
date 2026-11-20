"""Rebuild the fresh-allocation theorem, audit it, and optionally reopen the controls."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile

packet = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for key in ("production", "sdk", "out", "cases"):
    parser.add_argument("--" + key, type=lambda s: Path(s).resolve(), required=key != "cases")
a = parser.parse_args()
lean = a.sdk / "bin/lean"
prod = a.production / "lean"
lib = prod / ".lake/build/lib/lean"
cli = prod / ".lake/packages/Cli"
clilib = cli / ".lake/build/lib/lean"
expected = json.loads(gzip.decompress((packet / "bindings.json.gz").read_bytes()))
nodes = expected["nodes"]
owned = {m for m, v in nodes.items() if v["owner"] == "research"}
sha = lambda data: hashlib.sha256(data).hexdigest()

def verify_checkout(directory, commit):
    actual = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True)
    assert actual.strip() == commit, actual

verify_checkout(a.production, "cce725c43eee49df94334af6e4cbfd08a6ac00fe")
verify_checkout(cli, "7802da01beb530bf051ab657443f9cd9bc3e1a29")
assert subprocess.check_output([lean, "--version"], text=True).startswith("Lean (version 4.29.1,")
for m, row in nodes.items():
    if m in owned:
        continue
    src, obj = (cli, clilib) if row["owner"] == "Cli" else (prod, lib)
    assert sha((src / (m + ".lean")).read_bytes()) == row["sha256"], m
    assert sha((obj / (m + ".olean")).read_bytes()) == row["artifact"], m
a.out.mkdir()
stage = a.out / "proof"
obj = stage / "olean"
obj.mkdir(parents=True)
for file in lib.rglob("*"):
    rel = file.relative_to(lib)
    dst = obj / rel
    if file.is_dir():
        dst.mkdir(exist_ok=True)
    elif not any(rel.as_posix().startswith(m + ".") for m in owned):
        dst.symlink_to(file)
with tarfile.open(packet / "sources.tar.gz") as tar:
    assert set(tar.getnames()) == {m + ".lean" for m in owned}
    for m in owned:
        name = m + ".lean"
        data = tar.extractfile(name).read()
        assert sha(data) == nodes[m]["sha256"], m
        src = stage / name
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(data)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (obj, clilib))))
flags = ["-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
done = set()
while done != owned:
    m = max(m for m in owned - done if (set(nodes[m]["deps"]) & owned) <= done)
    subprocess.run([lean, *flags, "-o", obj / (m + ".olean"), stage / (m + ".lean")],
                   cwd=stage, env=env, check=True)
    done.add(m)
audit = subprocess.check_output([lean, *flags, packet / "Audit.lean"], cwd=stage, env=env)
assert audit == (packet / "audit.txt").read_bytes(), audit
print(audit.decode(), end="")
bindings = a.out / "bindings.json.gz"
subprocess.run([sys.executable, packet / "inventory.py", stage, a.production, a.sdk, bindings], check=True)
assert json.loads(gzip.decompress(bindings.read_bytes())) == expected
if a.cases:
    result = subprocess.check_output([lean, *flags, packet / "EvalFresh.lean"], cwd=stage,
                                     env=dict(env, SONAME_CASES=str(a.cases)))
    assert result == (packet / "expected.tsv").read_bytes(), result
    (a.out / "outcomes.tsv").write_bytes(result)
    print(result.decode(), end="")
