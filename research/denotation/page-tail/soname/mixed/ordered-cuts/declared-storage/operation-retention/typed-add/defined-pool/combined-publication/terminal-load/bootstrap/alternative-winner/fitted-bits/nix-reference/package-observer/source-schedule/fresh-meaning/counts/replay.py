"""Recompile the eight count modules over the stored-meaning caller's frozen lower."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("lean", type=Path)
p.add_argument("lower", help="colon-separated import roots containing RolePlan and its frozen ancestors")
p.add_argument("images", type=Path, help="directory containing all32, last31, separated, overlap .so")
args = p.parse_args()
here = Path(__file__).resolve().parent
lean = args.lean.resolve()
roots = [Path(x).resolve() for x in args.lower.split(os.pathsep)]
modules = "HashFrame MappedNameCells HashReplay HashSource CountSupports RolesLight CountsForRows CountPair".split()
ledger = json.load(gzip.open(here / "bindings.json.gz"))
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    t = Path(tmp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [t, *roots])),
               PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    for name, record in ledger.items():
        if name not in modules:
            part = Path(*name.split(".")).with_suffix(".olean")
            obj = next(root / part for root in roots if (root / part).is_file())
            assert digest(obj) == record["olean"], name
    for name in modules:
        src = t / (name + ".lean")
        shutil.copyfile(here / src.name, src)
        assert digest(src) == ledger[name]["source"], name
        obj = src.with_suffix(".olean")
        subprocess.run([lean, "-DwarningAsError=true", "-o", obj.name, src.name], cwd=t, env=env, check=True)
        assert digest(obj) == ledger[name]["olean"], name
    subprocess.run([lean.parent / "leanchecker", "CountPair"], cwd=t, env=env, check=True)
    inputs = [str(args.images.resolve() / (n + ".so")) for n in ("all32", "last31", "separated", "overlap")]
    out = subprocess.check_output([lean, "-DwarningAsError=true", "--run", here / "CountCases.lean", *inputs],
                                  cwd=t, env=env, text=True)
    assert out == (here / "cases.log").read_text(), out
    print(out, end="")
