"""Add the two comparison declarations to an already authenticated release replay."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIN = "b75db648d92d36defec6c990f74a05c3441ebaad5a3bb00725ed4ab41120e03a"

def compare(work, env, lib):
    native = lib.parents[1] / "bin/patchelf"
    assert hashlib.sha256(native.read_bytes()).hexdigest() == PIN
    for m in ("First", "Shadow"):
        shutil.copyfile(HERE / (m + ".lean"), work / (m + ".lean"))
        subprocess.run(["lean", "-DwarningAsError=true", "-o", m+".olean", m+".lean"], cwd=work, env=env, check=True)
    for name, digest in json.loads((HERE / "bindings.json").read_text()).items():
        assert hashlib.sha256((work/name).read_bytes()).hexdigest() == digest, name
    roots = ("CommandLaw.firstBuild", "shadowed")
    (work / "AuditFirst.lean").write_text("import Shadow\n" + "".join(f"#print axioms {r}\n" for r in roots))
    report = subprocess.check_output(["lean", "-o", "AuditFirst.olean", "AuditFirst.lean"], cwd=work, env=env, text=True)
    assert report.splitlines() == [f"'{r}' depends on axioms: [propext, Classical.choice, Quot.sound]" for r in roots]
    subprocess.run(["leanchecker", "--fresh", "AuditFirst"], cwd=work, env=env, check=True)
    subprocess.run([sys.executable, HERE/"packages.py", native], cwd=work, env=env, check=True)

if __name__ == "__main__":
    sys.argv.extend(["--release", "named-path-cache"])
    runpy.run_path(str(HERE.parent/"repeat/replay.py"))["main"](compare)
