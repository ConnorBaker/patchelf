"""Repeat the actual research CLI and source diagnostics on source-pinned ELF cases."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
for name in ["lake", "mathlib", "imports", "out"]:
    parser.add_argument("--" + name, type=Path, required=True)
parser.add_argument("--true", type=Path, help="Optional external source for the pinned installed true case.")
parser.add_argument("--retained", action="store_true", help="Also test the stronger application and its live alias.")
a = parser.parse_args()
out = a.out.resolve()
out.mkdir(exist_ok=False)
base = (here.parent / "runtime-newtext/fixtures/apt.elf").read_bytes()
digest = lambda data: hashlib.sha256(data).hexdigest()
env = {k: os.environ[k] for k in ["PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME"] if k in os.environ}
env["LEAN_PATH"] = str(a.imports.resolve())

def run(module, args):
    proc = subprocess.run([a.lake.resolve(), "env", "lean", "-DwarningAsError=true",
                           "-DmaxHeartbeats=200000", "--run", here / "sources" / (module + ".lean"),
                           *args], cwd=a.mathlib.resolve(), env=env, capture_output=True, text=True)
    return {"exit": proc.returncode, "stdout": proc.stdout, "stderr": proc.stderr}

records = []
for case in json.loads((here / "cases.json").read_text()):
    if case["base"] == "true" and a.true is None:
        records.append({"name": case["name"], "status": "external source omitted"})
        continue
    data = bytearray(base if case["base"] == "apt" else a.true.read_bytes())
    for pos, original, replacement in case["patches"]:
        assert data[pos] == original
        data[pos] = replacement
    assert digest(data) == case["source_sha256"]
    folder = out / case["name"]
    folder.mkdir()
    src, dst = folder / "input.elf", folder / "output.elf"
    src.write_bytes(data)
    cmd = run("SingleSourceMain", [src, dst, case["request"]])
    check = run("SingleSourceResourcesMain", [src, case["request"]])
    assert (cmd["exit"] == 0) == case["expected_accept"] and check["exit"] == 0, (cmd,check)
    assert ("resources=true" in check["stdout"]) == case["expected_accept"]
    assert (digest(dst.read_bytes()) if dst.exists() else None) == case["output_sha256"]
    assert digest(src.read_bytes()) == case["source_sha256"]
    records.append({"name": case["name"], "writer": cmd, "diagnostic": check})
if a.retained:
    for alias in [False, True]:
        data = bytearray(base)
        if alias:
            assert int.from_bytes(data[768:772], "little") == 56
            data[768:772] = (1691).to_bytes(4,"little")
        tag = "nonzero-empty" if alias else "ordinary"
        src, dst = out / f"strong-{tag}.elf", out / f"strong-{tag}-out.elf"
        src.write_bytes(data)
        result = run("SingleSourceRetainedMain", [src,dst,"$ORIGIN/lib"])
        assert (result["exit"] == 0) == (not alias)
        if alias:
            assert not dst.exists() and "retained elected name aliases new write" in result["stderr"]
        else:
            assert digest(dst.read_bytes()) == digest((out / "ordinary/output.elf").read_bytes())
        records.append({"name": "strong-"+tag, "writer": result})
(out / "report.json").write_text(json.dumps(records,indent=2) + "\n")
