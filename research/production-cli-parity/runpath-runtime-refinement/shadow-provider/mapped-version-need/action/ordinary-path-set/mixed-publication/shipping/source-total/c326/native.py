"""Reproduce both real c326 file edits and stock i386 lazy/eager provider calls."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ["repo","editor","qemu","loader"]:
    parser.add_argument("--"+arg, type=Path, required=True)
args = parser.parse_args()
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
expected = json.loads(Path(__file__).with_name("native.json").read_text())
assert digest(args.editor) == expected["editor"]
archive = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz"
kit = subprocess.check_output(["git","-C",args.repo,"show","7cbfc816fe0e4441d53f39149a01c780f62cddaf:"+archive])
with tempfile.TemporaryDirectory(prefix="mixed-guest-") as scratch:
    root = Path(scratch)
    (root/"guest/lib").mkdir(parents=True)
    (root/"a").mkdir()
    shutil.copy(args.loader,root/"guest/lib/ld-linux.so.2")
    with tarfile.open(fileobj=io.BytesIO(kit)) as files:
        for name in ["one","old.so","both.so"]:
            (root/name).write_bytes(files.extractfile(name).read())
    shutil.copy(root/"old.so",root/"a/libchoice.so")
    for name in ["VER_2","choice"]:
        shutil.copy(root/"both.so",root/"a"/name)
        row = next(row for row in expected["cases"] if row["target"] == name)
        assert digest(root/"one") == row["source"]
        out = root/("edited-"+name)
        subprocess.run([args.editor.resolve(),"--set-rpath","$ORIGIN/a","--replace-needed","libchoice.so",
                        name,"--output",out,root/"one"],check=True)
        assert digest(out) == row["out"]
        for eager in [False,True]:
            run = subprocess.run([args.qemu.resolve(),"-L",root/"guest",*(["-E","LD_BIND_NOW=1"] if eager else []),out],
                                 env={"PATH":os.environ["PATH"],"LC_ALL":"C"},capture_output=True)
            assert run.returncode == row["guest"], (name,eager,run.stderr)
    print("two selected commands; all four lazy/eager guest exits match")
