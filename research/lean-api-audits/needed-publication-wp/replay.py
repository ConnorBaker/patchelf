"""Recheck actual public caller variants using the verified product and research prefix."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("product", "proof", "sdk", "rc", "out"):
    parser.add_argument("--" + arg, type=Path, required=True)
args = parser.parse_args()
prod, proof, sdk, rc, out = (getattr(args, k).resolve() for k in ("product", "proof", "sdk", "rc", "out"))
assert subprocess.check_output(["git", "-C", prod, "rev-parse", "HEAD"], text=True).strip() == "224fda7e14e4d94fc156c44cebd0eac51e7bad95"
out.mkdir(exist_ok=False)
base = Path(__file__).resolve().parent
src = (proof / "SelectedMain.lean").read_text()
needle = "import PublishableChoice\n"
assert src.count(needle) == 1
env = {"HOME": os.environ["HOME"], "PATH": str(sdk) + os.pathsep + os.environ["PATH"],
       "LEAN_PATH": os.pathsep.join(map(str, (out, proof, prod/"lean/.lake/build/lib/lean", prod/"lean/.lake/packages/Cli/.lake/build/lib/lean")))}
lean = [sdk/"lean", "-j1", "-DmaxHeartbeats=200000", "-DwarningAsError=true"]
def run(argv, environment=env):
    subprocess.run(argv, cwd=out, env=environment, check=True)
for file in base.glob("*.lean"):
    shutil.copy2(file, out)
for name in ("WPMatched", "DirectEta", "Failure"):
    run([*lean, "-o", name+".olean", name+".lean"])
    if name != "Failure":
        top = name + "Main"
        (out/(top+".lean")).write_text(src.replace(needle, "import "+name+"\n"))
        run([*lean, "-o", top+".olean", top+".lean"])
        run([sdk/"leanchecker", top])
run([*lean, "--run", "Imports.lean", "SelectedMain", "WPMatchedMain", "DirectEtaMain"])
def modules(name):
    return set((out/(name+".imports")).read_text().splitlines())
old = modules("SelectedMain")
assert len(old) == 2189 and "Std.Do" in old
for variant in ("WPMatched", "DirectEta"):
    new = modules(variant+"Main")
    assert old - new == {"SelectedMain", "PublishableChoice"}
    assert new - old == {variant+"Main", variant}
run([rc/"lean", "-DwarningAsError=true", "TotalRC.lean"],
    {"HOME": os.environ["HOME"], "PATH": str(rc) + os.pathsep + os.environ["PATH"]})
