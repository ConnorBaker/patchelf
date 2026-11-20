"""Rebuild the candidate and compare the complete old and new command qualifications."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile

from originals import generate


def digest(data):
    return hashlib.sha256(data).hexdigest()


p = argparse.ArgumentParser(description=__doc__)
for key in ("production", "sdk", "arm", "s390x", "out"):
    p.add_argument("--" + key, type=lambda s: Path(s).resolve(), required=True)
a = p.parse_args()
packet = Path(__file__).resolve().parent
parent = packet.parent
prod = a.production / "lean"
lib = prod / ".lake/build/lib/lean"
cli = prod / ".lake/packages/Cli/.lake/build/lib/lean"
editor = prod / ".lake/build/bin/patchelf"
lean = a.sdk / "bin/lean"
stage = a.out / "candidate"
obj = stage / "olean"
assert subprocess.check_output(["git", "-C", a.production, "rev-parse", "HEAD"], text=True).strip() == "cce725c43eee49df94334af6e4cbfd08a6ac00fe"
assert digest(editor.read_bytes()) == "6bac92f88244089447f354a1f4961ef95422b62010c07eb073695879becfa685"
assert subprocess.check_output([lean, "--version"], text=True).startswith("Lean (version 4.29.1,")
a.out.mkdir()
obj.mkdir(parents=True)
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (obj, cli))))
flags = ["-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
baseline = json.loads(gzip.decompress((parent / "bindings.json.gz").read_bytes()))
expected = json.loads(gzip.decompress((packet / "bindings.json.gz").read_bytes()))
nodes = baseline["nodes"]
owned = {m for m, row in nodes.items() if row["owner"] == "research"}
for path in lib.rglob("*"):
    rel = path.relative_to(lib)
    dst = obj / rel
    if path.is_dir():
        dst.mkdir(exist_ok=True)
    elif not any(rel.as_posix().startswith(m + ".") for m in owned):
        dst.symlink_to(path)
archive = parent.parents[1] / "runpath-runtime-refinement/shadow-provider/mapped-version-need/original-occurrence-success-136/sources.tar.gz"
with tarfile.open(archive) as tar:
    for m in owned:
        name = m + ".lean"
        base = parent / "sources" / name
        old = base.read_bytes() if base.exists() else tar.extractfile(name).read()
        assert digest(old) == nodes[m]["sha256"], m
        candidate = packet / "sources" / name
        data = candidate.read_bytes() if candidate.exists() else old
        assert digest(data) == expected["nodes"][m]["sha256"], m
        dest = stage / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
done = set()
order = []
while done != owned:
    m = max(m for m in owned - done if (set(nodes[m]["deps"]) & owned) <= done)
    subprocess.run([lean, *flags, "-o", obj / (m + ".olean"), stage / (m + ".lean")],
                   cwd=stage, env=env, check=True)
    order.append(m)
    done.add(m)
(a.out / "build-order.json").write_text(json.dumps(order, indent=2))
subprocess.run([lean, *flags, parent / "Audit.lean"], cwd=stage, env=env, check=True)

controls = json.loads((parent / "controls.json").read_text())
for arch in ("arm", "s390x"):
    assert digest(getattr(a, arch).read_bytes()) == controls[arch]["source"]
cases = []
for label, case in controls.items():
    src, dst = stage / (label + " input.so"), stage / (label + " output.so")
    data = bytearray(getattr(a, case["base"]).read_bytes()[:case["length"]])
    data.extend(bytes(case["length"] - len(data)))
    for off, value in case["changes"]:
        change = bytes.fromhex(value)
        data[off:off + len(change)] = change
    assert digest(data) == case["source"]
    src.write_bytes(data)
    subprocess.run([editor, "--set-soname", case["request"], "--output", dst, src], check=True)
    assert digest(dst.read_bytes()) == case["output"] and digest(src.read_bytes()) == case["source"]
    cases.append("\t".join(map(str, (label, src, case["extent"], case["request"], dst))))
path = stage / "cases.tsv"
path.write_text("\n".join(cases) + "\n")
out = subprocess.check_output([lean, *flags, parent / "Eval.lean"],
                              cwd=stage, env=dict(env, SONAME_CASES=str(path)))
assert out == (parent / "expected.tsv").read_bytes()
(a.out / "outcomes.tsv").write_bytes(out)
subprocess.run([lean, *flags, "--run", packet / "Identity.lean", stage / "identity input.so",
                controls["identity"]["request"]], cwd=stage, env=env, check=True)

laws = a.out / "comparison"
laws.mkdir()
generate(parent / "sources", laws)
modules = ["OldRoles", "OldVersion", "OldLinked", "OldRelocs", "OldPublic",
           "RoleLaw", "Sources", "Equivalence", "AllDomains"]
for m in modules:
    checked = packet / "comparison" / (m + ".lean")
    if checked.exists():
        shutil.copy(checked, laws / checked.name)
    subprocess.run([lean, *flags, "-o", laws / (m + ".olean"), laws / (m + ".lean")], cwd=laws,
                   env=dict(env, LEAN_PATH=os.pathsep.join(map(str, (laws, obj, cli)))), check=True)
report = a.out / "bindings.json.gz"
subprocess.run([sys.executable, parent / "inventory.py", stage, a.production, a.sdk, report], check=True)
actual = json.loads(gzip.decompress(report.read_bytes()))
assert actual == expected
assert all(v == baseline["nodes"][m] for m, v in actual["nodes"].items() if v["owner"] != "research")
