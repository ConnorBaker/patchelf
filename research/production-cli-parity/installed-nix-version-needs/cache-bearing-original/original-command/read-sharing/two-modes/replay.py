"""Strictly rebuild the source-reverse of the concrete two-mode original command."""
import argparse
import concurrent.futures
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("base", "sdk", "work"):
    parser.add_argument("--" + arg, required=True, type=Path)
parser.add_argument("--jobs", type=int, default=2)
args = parser.parse_args()
base, sdk, work = (v.resolve() for v in (args.base, args.sdk, args.work))
work.mkdir(parents=True, exist_ok=False)
here = Path(__file__).resolve().parent
roster = json.loads(gzip.decompress((here / "closure.json.gz").read_bytes()))
env = dict(os.environ, LEAN_PATH=str(work) + ":" + str(base / "lib"), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])

def check(path, expected):
    with path.open("rb") as f:
        if hashlib.file_digest(f, "sha256").hexdigest() != expected:
            raise ValueError(f"unexpected input or output hash {path}")

def sourcepath(name):
    return Path(*name.split(".")).with_suffix(".lean")

done = set()
with tarfile.open(here / "default-sources.tar.gz") as archive:
    for n, row in roster.items():
        stem = sourcepath(n)
        route = row["source"]
        if route == "baseline":
            check(base / "src" / stem, row["sha"])
            check(base / "lib" / stem.with_suffix(".olean"), row["olean"])
            done.add(n)
            continue
        target = work / stem
        if route == "rebuild-baseline":
            target.write_bytes((base / "src" / stem).read_bytes())
        elif route == "parent":
            target.write_bytes((here.parent / "src" / stem).read_bytes())
        elif route == "default-source":
            target.write_bytes(archive.extractfile(n + ".lean").read())
        else:
            target.write_bytes((here / "src" / stem).read_bytes())
        check(target, row["sha"])
for path, digest in {path: val for row in roster.values() for path, val in row["sdk"].items()}.items():
    check(sdk / path, digest)
rebuilt = len(roster) - len(done)
def build(name):
    r = roster[name]
    for dep, expected in r["direct"].items():
        prefix = base / "lib" if roster[dep]["source"] == "baseline" else work
        check(prefix / sourcepath(dep).with_suffix(".olean"), expected)
    stem = sourcepath(name)
    with (work / (name + ".log")).open("w") as log:
        subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", stem.with_suffix(".olean"), stem],
                       cwd=work, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
    check(work / stem.with_suffix(".olean"), r["olean"])

waiting, active = set(roster) - done, {}
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while waiting or active:
        for name in sorted(waiting):
            if len(active) == args.jobs:
                break
            if roster[name]["direct"].keys() <= done:
                waiting.remove(name)
                active[pool.submit(build, name)] = name
        if not active:
            raise ValueError("cyclic source graph")
        for job in concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED).done:
            done.add(active.pop(job))
            job.result()
for n in ("CacheModeUseful", "CacheModeWitness"):
    subprocess.run([sdk / "bin/leanchecker", n], env=env, cwd=work, check=True)
print(f"Verified {len(roster)} modules across the useful theorem and the runnable case, {rebuilt} rebuilt.")
