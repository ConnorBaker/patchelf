"""Build the proof transport against an already verified production checkout and run its file controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
for flag in ("research", "production", "sdk", "cli", "output"):
    args.add_argument("--" + flag, type=Path, required=True)
args.add_argument("--verified-objects", type=Path, help="Rebind and hash these already verified research objects")
a = args.parse_args()
research, production, sdk, cli, output = (p.resolve() for p in (a.research, a.production, a.sdk, a.cli, a.output))
output.mkdir(exist_ok=False)
def git(repo, *cmd):
    return subprocess.check_output(["git", "-C", repo, *cmd])
revision = git(production, "rev-parse", "HEAD").decode().strip()
receipts = [json.loads(p.read_text()) for p in (here / "receipt.json", here / "proof-successor.json", here / "argv-receipt.json")]
expected = next(r for r in receipts if r["production"] == revision)
assert hashlib.sha256(cli.read_bytes()).hexdigest() == expected["cli_sha256"]
assert hashlib.sha256((here / "proof-transport.patch").read_bytes()).hexdigest() == expected["proof_patch_sha256"]
catalogue = json.loads(git(research, "show", expected["research"] +
    ":research/production-cli-parity/path-insertion/comparison/public/verified-imports.json"))
src, obj = output / "src", output / "olean"
src.mkdir()
obj.mkdir()
modules = catalogue["modules"]
if "argv_patch_sha256" in expected:
    assert hashlib.sha256((here / "argv-transport.patch").read_bytes()).hexdigest() == expected["argv_patch_sha256"]
    for rel, digest in expected["private_sdk_facets"].items():
        assert hashlib.sha256((sdk / "lib/lean" / rel).read_bytes()).hexdigest() == digest
    modules["LiteralDash"] = dict(group="research", imports=[], file="LiteralDash.lean",
                                  source_sha256=expected["bindings"]["LiteralDash"]["source"])
    modules["InsertionOutput"]["imports"].append("LiteralDash")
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
    source = ((here / "LiteralDash.lean").read_bytes() if name == "LiteralDash"
              else git(research, "show", expected["research"] + ":" + m["file"]))
    if name == "Ordered":
        source = source.replace(b"import Patchelf.Elf.ClassPlacement\n", b"import OriginalFields\n", 1)
    assert hashlib.sha256(source).hexdigest() == m["source_sha256"]
    p = output / m["file"]
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(source)
subprocess.run(["patch", "-p1", "-i", here / "proof-transport.patch"], cwd=output, check=True)
if "argv_patch_sha256" in expected:
    subprocess.run(["patch", "-p1", "-i", here / "argv-transport.patch"], cwd=output, check=True)
prod = production / "lean"
lp = os.pathsep.join(str(p) for p in (obj, prod / ".lake/build/lib/lean", prod / ".lake/packages/Cli/.lake/build/lib/lean"))
env = dict(os.environ, LEAN_PATH=lp)
lean = [str(sdk / "bin/lean"), "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-j1"]
for name in order:
    data = (output / modules[name]["file"]).read_bytes()
    assert hashlib.sha256(data).hexdigest() == expected["bindings"][name]["source"]
    (src / (name + ".lean")).write_bytes(data)
    dependencies = subprocess.check_output(lean + ["--deps", name + ".lean"], env=env, cwd=src, text=True)
    roots = {"research": obj, "Cli": prod / ".lake/packages/Cli/.lake/build/lib/lean",
             "production": prod / ".lake/build/lib/lean", "sdk": sdk / "lib/lean"}
    bound = {}
    for line in dependencies.splitlines():
        artifact = Path(line).resolve()
        group, base = next((g, b) for g, b in roots.items() if artifact.is_relative_to(b))
        local = artifact.relative_to(base)
        key = local.stem if group == "research" else local.as_posix()
        bound[group + ":" + key] = hashlib.sha256(artifact.read_bytes()).hexdigest()
    assert bound == expected["bindings"][name]["imports"], name
    artifact = obj / (name + ".olean")
    if a.verified_objects:
        shutil.copyfile(a.verified_objects / artifact.name, artifact)
    else:
        subprocess.run(lean + ["-o", artifact, name + ".lean"], env=env, cwd=src, check=True)
    assert hashlib.sha256(artifact.read_bytes()).hexdigest() == expected["bindings"][name]["olean"], name
    if name == "LiteralDash":
        for filename, digest in expected["additional_module_facets"].items():
            if a.verified_objects:
                shutil.copyfile(a.verified_objects / filename, obj / filename)
            assert hashlib.sha256((obj / filename).read_bytes()).hexdigest() == digest
wrapper = output / "lean"
wrapper.write_text("#!/bin/sh\nexport LEAN_PATH=" + shlex.quote(lp) + "\nexec " + shlex.join(lean) + ' "$@"\n')
wrapper.chmod(0o755)
driver = research / "research/production-cli-parity/path-insertion/source-stage/replay-certified.py"
subprocess.run([sys.executable, driver, "--lean", wrapper, "--patchelf", cli], check=True)
