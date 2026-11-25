"""Replay the prior public RUNPATH observations on the combined role-aware command."""
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
JOINT = HERE.parent
EXPECTED = "5ea41e50c21cb525decee883b03b87c7f9656c246790e5e327f75dfc534a8a3d"


def compare(name, report, *keys):
    data = (JOINT / name).read_bytes()
    original = json.loads(data)
    field = original
    for key in keys[:-1]:
        field = field[key]
    field[keys[-1]] = EXPECTED
    assert original == report, name
    return hashlib.sha256(data).hexdigest()


def check(native):
    assert hashlib.sha256(native.read_bytes()).hexdigest() == EXPECTED
    refs = {}
    for script, source, keys in [
        ("alignment/check.py", "alignment/corrected.json", ["native"]),
        ("callbacks/check.py", "callbacks/results.json", ["candidate"]),
        ("suite/replay.py", "suite/result-321bfcbc.json", ["roles", "candidate", "native"]),
    ]:
        result = subprocess.check_output([sys.executable, "-B", JOINT / script, native])
        refs[source] = compare(source, json.loads(result), *keys)
    for source in ("roots/result.json", "package/results.json"):
        program = runpy.run_path(str((JOINT / source).with_name("check.py")))
        with tempfile.TemporaryDirectory(prefix="patchelf-first-path-compare-") as directory:
            result = program["check"](Path(directory), native)
        refs[source] = compare(source, result, "native")
    sdk = runpy.run_path(str(HERE / "build.py"))["source"]["h"]["SDK"]
    with tempfile.TemporaryDirectory(prefix="patchelf-debug-tag-") as tmp:
        env = os.environ | {"PATH": str(sdk) + ":" + os.environ["PATH"],
                            "LEAN_PATH": os.pathsep.join([tmp, str(native.parents[1] / "lib/lean")])}
        for source in (JOINT / "debug/Debug.lean", HERE / "DebugTag.lean"):
            shutil.copy(source, tmp)
            subprocess.run(["lean", "-DwarningAsError=true", "-o", source.stem + ".olean", source.name],
                           check=True, cwd=tmp, env=env)
        subprocess.run(["leanchecker", "--fresh", "DebugTag"], check=True, cwd=tmp, env=env)
    return dict(native=EXPECTED, matching_reference_records=refs, debug_tag_kernel="passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-compare-editor-") as directory:
        native = (Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else
                  runpy.run_path(str(HERE / "build.py"))["build"](Path(directory)))
        print(json.dumps(check(native), indent=2))
