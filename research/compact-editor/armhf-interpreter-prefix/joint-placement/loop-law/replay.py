"""Rebuild the two original clients or use an existing frozen lower with --lower."""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FRESH = HERE.parent / "fresh-selection"
MAPPED = HERE.parent / "mapped-allocation" / "Mapped.lean"
PARENT = runpy.run_path(str(FRESH / "replay.py"))

def replay(sdk, lower, work):
    env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}")
    source = work / "source"
    source.mkdir()
    PARENT["materialize"](source)
    shutil.copyfile(MAPPED, source / "Mapped.lean")
    def command(args, cwd, output=False):
        return subprocess.run(args, cwd=cwd, check=True, env=env,
                              stdout=subprocess.PIPE if output else None, text=True).stdout
    def compile_at(name, cwd):
        command(["lean", "-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], cwd)
    if lower is None:
        lower = source
        env["LEAN_PATH"] = str(lower)
        for mod in PARENT["LOWER"] + PARENT["PROOFS"][:-1]:
            compile_at(mod, lower)
    for branch, leaf in (("original", None), ("direct", "YieldList"), ("wp", "WpList")):
        stage = work / branch
        stage.mkdir()
        env["LEAN_PATH"] = f"{stage}:{lower}"
        for name in ("Mapped", "Exact"):
            shutil.copyfile(source / f"{name}.lean", stage / f"{name}.lean")
        if leaf:
            command(["patch", "-s", "-p1", "-i", HERE / f"{branch}.patch"], stage)
            shutil.copyfile(HERE / f"{leaf}.lean", stage / f"{leaf}.lean")
            compile_at(leaf, stage)
        for name in ("Mapped", "Exact"):
            compile_at(name, stage)
            command(["leanchecker", name], stage)
        if branch == "direct":
            shutil.copyfile(HERE / "Counter.lean", stage / "Counter.lean")
            compile_at("Counter", stage)
        modules = command(["lean", "--run", HERE / "Graph.lean", "Exact", "Mapped"], stage, True).splitlines()
        paths = [Path(*name.split(".")).with_suffix(".lean") for name in modules]
        used = [next((home / p for home in [stage, source] if (home / p).exists()), None) for p in paths]
        used = [p for p in used if p]
        print(branch, "project modules/lines, SDK modules:", len(used),
              sum(len(p.read_bytes().splitlines()) for p in used), len(modules)-len(used), flush=True)

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdk",type=Path,help="Lean 4.29.1 bin directory")
    parser.add_argument("--lower",type=Path,help="Existing flat exact-final project prefix with Publication.olean")
    args=parser.parse_args()
    with TemporaryDirectory(prefix="lean-yield-list-") as d:
        replay(args.sdk.resolve(), args.lower.resolve() if args.lower else None, Path(d))
