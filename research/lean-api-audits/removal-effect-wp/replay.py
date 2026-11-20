"""Recheck the two competing removal proofs on one original selected import tree."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("sdk", type=Path, help="Lean 4.29.1 bin directory")
parser.add_argument("bound", type=Path, help="original complete runtime-stop-public .olean tree")
parser.add_argument("sources", type=Path, help="original three importing theorem/qualifier sources")
parser.add_argument("out", type=Path, help="new working directory")
parser.add_argument("--cases", type=Path, help="original expectations with local fixture paths")
parser.add_argument("--case-runner", type=Path, help="verification/replay-source-witness.py in baseline checkout")
args = parser.parse_args()
sdk, bound, sources, out = map(Path.resolve, (args.sdk, args.bound, args.sources, args.out))
here = Path(__file__).resolve().parent
out.mkdir()
for side in ["direct", "wp"]:
    work = out / side
    shutil.copytree(here / side, work)
    mods = ["ReachedWP", "RemoveFile"] if side == "wp" else ["RemoveFile"]
    for mod in ["RemoveCommand", "StopQualified", "StopQualifiedMain"]:
        shutil.copyfile(sources / (mod + ".lean"), work / (mod + ".lean"))
        mods.append(mod)
    if side == "wp":
        mods.append("Effects")
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str,[work,bound])))
    def run(command):
        subprocess.run(command, cwd=work, env=env, check=True)
    for mod in mods:
        run([sdk/"lean", "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
             "-o", mod+".olean", mod+".lean"])
    for mod in ["StopQualified", "StopQualifiedMain"] + (["Effects"] if side == "wp" else []):
        run([sdk/"leanchecker", mod])
    if args.cases:
        driver = here.parent.parent / "production-cli-parity/ordinary-print-rpath/runtime-stop-public/verification/replay-source-witness.py"
        run(["python3", args.case_runner.resolve() if args.case_runner else driver, sdk/"lean", args.cases.resolve(), work/"witness.tsv"])
