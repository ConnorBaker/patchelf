"""Compare DynTag equality in two pinned Basic.lean revisions using the given Layout build."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

REFS = {
    "original": "edf21a184ed8a642fd61429deb932266e04d1b83",
    "derived": "b191031919204b916e6e5aa0c0a303f7cd8822c7",
}
SOURCE = Path("Patchelf/Elf/Basic.lean")
parser = argparse.ArgumentParser(description=__doc__)
for arg in ["repo", "lean", "imports", "output"]:
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
repo, lean, imports, output = (p.resolve() for p in (args.repo, args.lean, args.imports, args.output))
output.mkdir(parents=True, exist_ok=False)
controls = Path(__file__).resolve().with_name("Control.lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "4.29.1" not in version:
    raise SystemExit(f"unexpected Lean: {version}")
runs = []
for variant in ["original", "derived", "derived", "original", "original", "derived"]:
    root = output / variant
    source = root / SOURCE
    source.parent.mkdir(parents=True, exist_ok=True)
    raw = subprocess.check_output(["git", "-C", repo, "show", f"{REFS[variant]}:lean/{SOURCE}"])
    source.write_bytes(raw)
    lib = root / "lib"
    elf = lib / SOURCE.parent
    elf.mkdir(parents=True, exist_ok=True)
    for layout in (imports / SOURCE.parent).glob("Layout.*"):
        link = elf / layout.name
        if not link.exists():
            link.symlink_to(layout)
    olean, cfile = elf / "Basic.olean", root / "Basic.c"
    env = dict(os.environ, LEAN_PATH=str(imports))
    start = time.monotonic()
    proc = subprocess.Popen([lean, "-DwarningAsError=true", "-o", olean, "-c", cfile, SOURCE],
                            cwd=root, env=env)
    _, status, usage = os.wait4(proc.pid, 0)
    proc.returncode = os.waitstatus_to_exitcode(status)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    runs.append(dict(variant=variant, source_sha256=hashlib.sha256(raw).hexdigest(),
                     wall_seconds=time.monotonic()-start, peak_kib=usage.ru_maxrss,
                     user_seconds=usage.ru_utime, system_seconds=usage.ru_stime,
                     olean_bytes=olean.stat().st_size, c_bytes=cfile.stat().st_size))
for variant in REFS:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(output/variant/"lib"), str(imports)]))
    result = subprocess.check_output([lean, "-DwarningAsError=true", "--run", controls], env=env, text=True)
    (output / variant / "controls.txt").write_text(result)
(output / "results.json").write_text(json.dumps(dict(lean=version, runs=runs), indent=2) + "\n")
