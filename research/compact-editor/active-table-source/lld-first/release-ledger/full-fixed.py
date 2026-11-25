"""Rebuild the pinned upstream fixtures and run every distinct fixed-PATH Automake script."""
import argparse
import io
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
extra = runpy.run_path(str(HERE.parent / "occurrence-suite-extra/replay.py"))
ROOT, UPSTREAM, driver = (extra[k] for k in ("ROOT", "UPSTREAM", "DRIVER"))
digest, load, store, manifest = (extra["COLLECT"][k] for k in ("digest", "load", "store", "manifest"))
SOURCE = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
NATIVE = "d160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff"

def replay(work, selected):
    assert digest(selected) == NATIVE
    stock = work / "stock"
    with tarfile.open(fileobj=io.BytesIO(extra["git"]("archive", UPSTREAM))) as archive:
        archive.extractall(stock, filter="data")
    makefile = work / "fixtures.mk"
    makefile.write_text("originals: $(check_PROGRAMS) $(check_DATA) $(check_SCRIPTS)\nlist-tests:\n\t@echo $(TESTS)\n")
    for cmd in (["./bootstrap.sh"], ["./configure", "CXXFLAGS=-g -O2 -ffile-prefix-map="+str(stock)+"=."],
                ["make", "-j4"], ["make", "-j4", "-C", "tests", "-f", "Makefile", "-f", makefile, "originals"]):
        subprocess.run(cmd, cwd=stock, env=extra["VERDEF"]["FIXED"], check=True, stdout=subprocess.DEVNULL)
    names = subprocess.check_output(["make","-s","-f","Makefile","-f",makefile,"list-tests"], cwd=stock/"tests", text=True).split()
    assert len(names) == 75 and len(set(names)) == 74
    cpp = work / "reference"
    shutil.copy(stock/"src/patchelf", cpp)
    (work/"qa").mkdir()
    pristine = work / "qa/pristine.tar"
    subprocess.run(["tar","cf",pristine,"tests"], cwd=stock, check=True)
    stock.rename(work/"configured")
    runner = work/"runner"
    runner.mkdir()
    shutil.copy(driver, runner/"ordinary.py")
    (runner/"ordinary-scripts.txt").write_text("\n".join(dict.fromkeys(names))+"\n")
    subprocess.run([sys.executable, "-B", runner/"ordinary.py", work, ROOT, "fixed", selected, selected, cpp], check=True)
    roles = {}
    for role in ("candidate","reference"):
        stem = work/("ordinary-fixed-"+role)
        roles[role] = {"run": json.loads(stem.with_suffix(".json").read_bytes()),
                       "logs": load(stem.with_suffix(".raw.json.gz"))}
    return {"upstream":UPSTREAM, "source":SOURCE, "selected":NATIVE, "reference":digest(cpp),
            "tree": extra["git"]("rev-parse",UPSTREAM+":tests").decode().strip(),
            "environment":extra["VERDEF"]["FIXED"], "driver":digest(driver), "fixtures":manifest(pristine), "roles":roles}

if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("selected", type=Path)
    p.add_argument("output", type=Path)
    args=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-full-fixed-") as tmp:
        store(args.output,replay(Path(tmp),args.selected.resolve()))
