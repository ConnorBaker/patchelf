"""Build the proof transport against an already verified production checkout and run its file controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
for flag in ("research", "production", "sdk", "cli", "output"):
    args.add_argument("--" + flag, type=Path, required=True)
a = args.parse_args()
research, production, sdk, cli, output = (p.resolve() for p in (a.research, a.production, a.sdk, a.cli, a.output))
output.mkdir(exist_ok=False)
def git(repo, *cmd):
    return subprocess.check_output(["git", "-C", repo, *cmd])
expected = json.loads((here / "receipt.json").read_text())
assert git(production, "rev-parse", "HEAD").decode().strip() == expected["production"]
catalogue = json.loads(git(research, "show", expected["research"] +
    ":research/production-cli-parity/path-insertion/comparison/public/verified-imports.json"))
src, obj = output / "src", output / "olean"
src.mkdir()
obj.mkdir()
modules = catalogue["modules"]
order = []
def elect(name):
    if name in order or modules[name]["group"] != "research":
        return
    for dep in modules[name]["imports"]:
        elect(dep)
    order.append(name)
elect("CertifiedWitness")
assert set(order) == set(expected["bindings"])
for name in order:
    m = modules[name]
    source = git(research, "show", expected["research"] + ":" + m["file"])
    if name == "Ordered":
        source = source.replace(b"import Patchelf.Elf.ClassPlacement\n", b"import OriginalFields\n", 1)
    assert hashlib.sha256(source).hexdigest() == m["source_sha256"]
    p = output / m["file"]
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(source)
subprocess.run(["patch", "-p1", "-i", here / "proof-transport.patch"], cwd=output, check=True)
prod = production / "lean"
lp = os.pathsep.join(str(p) for p in (obj, prod / ".lake/build/lib/lean", prod / ".lake/packages/Cli/.lake/build/lib/lean"))
env = dict(os.environ, LEAN_PATH=lp)
lean = [str(sdk / "bin/lean"), "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-j1"]
for name in order:
    data = (output / modules[name]["file"]).read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected["bindings"][name]["source"]
    (src / (name + ".lean")).write_bytes(data)
    subprocess.run(lean + ["-o", obj / (name + ".olean"), name + ".lean"], env=env, cwd=src, check=True)
wrapper = output / "lean"
wrapper.write_text("#!/bin/sh\nexport LEAN_PATH=" + shlex.quote(lp) + "\nexec " + shlex.join(lean) + ' "$@"\n')
wrapper.chmod(0o755)
driver = research / "research/production-cli-parity/path-insertion/source-stage/replay-certified.py"
subprocess.run([sys.executable, driver, "--lean", wrapper, "--patchelf", cli], check=True)
