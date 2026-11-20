"""Compile the checked source catalogue, or verify every binding of an existing build."""
import argparse
import gzip
import hashlib
import json
import os
import subprocess
import shutil
from pathlib import Path

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--sdk", required=True, type=Path)
ap.add_argument("--out", required=True, type=Path)
ap.add_argument("--verified", type=Path)
ap.add_argument("--case", action="append", nargs=3, metavar=("CACHE_SOURCE", "REQUEST", "EXPECTED"))
args = ap.parse_args()
here = Path(__file__).resolve().parent
sdk = args.sdk.resolve()
out = args.out.resolve()
out.mkdir(exist_ok=False)
src, lib = out / "lean", out / "lib"
src.mkdir()
lib.mkdir()
def load(name):
    return json.loads(gzip.decompress((here / name).read_bytes()))
catalogue = load("catalogue.json.gz")
bodies = load("sources.json.gz")
(out / "version").write_text(catalogue["version"])
environment = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
def run(args, **kwargs):
    return subprocess.run(args, cwd=src, env=environment, check=True, **kwargs)
for name, row in catalogue["modules"].items():
    rel = Path(*name.split(".")).with_suffix(".lean")
    file = src / rel
    file.parent.mkdir(exist_ok=True, parents=True)
    if (here / "source" / rel).exists():
        file.write_bytes((here / "source" / rel).read_bytes())
    else:
        file.write_text(bodies[name])
    assert sha(file) == row["sourceSha"], name
    deps = run([sdk/"bin/lean", "--deps", rel], capture_output=True, text=True).stdout.splitlines()
    binds = {("sdk/" + str(Path(p).relative_to(sdk)) if Path(p).is_relative_to(sdk)
              else "project/" + str(Path(p).relative_to(lib))): sha(Path(p)) for p in deps}
    assert binds == row["imports"], name
    dest = (lib / rel).with_suffix(".olean")
    dest.parent.mkdir(exist_ok=True, parents=True)
    if args.verified:
        for suffix in row["facets"]:
            donor = (args.verified.resolve() / rel).with_suffix(suffix)
            if name in catalogue["kernelRoots"]:
                shutil.copyfile(donor, dest.with_suffix(suffix))
            else:
                dest.with_suffix(suffix).symlink_to(donor)
    else:
        run([sdk/"bin/lean", "-DwarningAsError=true", "-o", dest, rel])
    for suffix, expected in row["facets"].items():
        assert sha(dest.with_suffix(suffix)) == expected, name
subprocess.run([sdk/"bin/leanchecker", *catalogue["kernelRoots"]], cwd=lib, env=environment, check=True)
for case in args.case or []:
    orig, req, exp = [str(Path(p).resolve()) for p in case]
    run([sdk/"bin/lean", "--run", "SharedCase.lean", orig, req, exp])
    run([sdk/"bin/lean", "--run", here / "checks/CombinedRoles.lean", orig, req, exp])
    whole = run([sdk/"bin/lean", "--run", here / "checks/CrossAcquireMain.lean", orig],
                text=True, capture_output=True)
    assert whole.stdout.strip() == ("sourceLinked=1; cleanLinked=1; sourceWorlds=5; cleanWorlds=5; "
                                    "meaningDerived=true; policiesDerived=true")
    ordered = run([sdk/"bin/lean", "--run", "ListCases.lean", orig, req], text=True, capture_output=True)
    assert ordered.stdout.splitlines() == [
        "combined=false Except.ok [(65536, 2), (32768, 2), (16384, 2), (8192, 2), (4096, 2)]",
        'combined=true Except.error "changed dynamic row cell"',
    ]
print(f'{len(catalogue["modules"])} source and import bindings verified')
