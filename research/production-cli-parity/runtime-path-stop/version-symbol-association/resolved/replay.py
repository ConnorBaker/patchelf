"""Verify the compound binding using existing compiler-produced DSOs and their real providers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from renumber import renumber

parser = argparse.ArgumentParser(description=__doc__)
for key in ["sdk", "lib", "editor", "fixtures", "work"]:
    parser.add_argument("--" + key, type=Path, required=True)
parser.add_argument("--prefix", default="", help="prefix used by an existing fixture run")
a = parser.parse_args()
work = a.work.resolve()
work.mkdir()
here = Path(__file__).resolve().parent
env = dict(os.environ, LEAN_PATH=f"{work}:{a.lib.resolve()}",
           PATH=str(a.sdk.resolve() / "bin") + ":" + os.environ["PATH"])
def run(*args):
    return subprocess.check_output(args, env=env, cwd=work, text=True).strip()

for module in ["ImportBinding", "BindingMain"]:
    name = module + ".lean"
    shutil.copy(here / name, work)
    run("lean", "-DwarningAsError=true", "-o", module + ".olean", name)
run("leanchecker", "ImportBinding", "BindingMain")
for d in ["old", "new"]:
    shutil.copytree(a.fixtures / d, work/d)
for dest in ["source", "emitted", "mutant"]:
    src = ("emitted-mutant" if dest == "mutant" and a.prefix else dest)
    shutil.copy(a.fixtures / (a.prefix + src + ".so"), work / (dest + ".so"))
run(a.editor.resolve(), "--set-rpath", "$ORIGIN/new", "--output", "current.so", "source.so")
assert (work/"current.so").read_bytes() == (work/"emitted.so").read_bytes()
(work/"renumbered.so").write_bytes(renumber((work/"emitted.so").read_bytes()))

report = {"files": {}, "pairs": {}}
for name in ["source", "emitted", "mutant", "renumbered"]:
    file = work/(name+".so")
    result = int(run(sys.executable, "-c",
        "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())", str(file)))
    assert result == (88 if name == "mutant" else 35)
    report["files"][name] = {"return": result, "sha256": hashlib.sha256(file.read_bytes()).hexdigest()}
for name, before, after, expect in [("set","source","emitted",True),
    ("mutant","emitted","mutant",False),("renumber","emitted","renumbered",True)]:
    rs = []
    for i, symbol in [(1,"anchor"),(2,"api")]:
        d = json.loads(run("lean","--run","BindingMain.lean",before+".so",after+".so",str(i)))
        assert d["equal"] == (expect or i == 1)
        for side in ["before","after"]:
            worlds = d[side]
            assert sorted(p for p,_ in worlds) == [4096,8192,16384,32768,65536]
            assert all(len(rows) == 2 and all(row["name"] == symbol and
                row["binding"]["provider"] == "libhiapi.so" for row in rows) for _, rows in worlds)
        rs.append({"ordinal": i, "equal": d["equal"], "before": d["before"][0][1][0],
                   "after": d["after"][0][1][0]})
    report["pairs"][name] = rs
print(json.dumps(report, indent=2, sort_keys=True))
