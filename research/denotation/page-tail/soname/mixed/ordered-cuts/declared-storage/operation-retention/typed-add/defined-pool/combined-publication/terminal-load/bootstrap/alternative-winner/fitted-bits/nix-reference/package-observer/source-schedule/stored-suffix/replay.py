"""Use the bound 4.29.1 window-reader prefix or reconstruct it from its published parent."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(SOURCE))
import replay as parent
import reader

def run(w, sdk, base, tiers):
    if base:
        normal, _, _ = parent.graph(w, base, sdk / "lean")
        extra = w / "read"
        extra.mkdir()
        (extra / "NoteMemoryView.lean").write_text(json.load(gzip.open(
            SOURCE.parents[2] / "ordinary-source/validator-source.json.gz"))["NoteMemoryView"])
        shutil.copyfile(reader.HEADER, extra / "HeaderByte.lean")
        shutil.copyfile(SOURCE / "Read.lean", extra / "Read.lean")
        tiers = [extra, normal, base]
        for n in ("NoteMemoryView", "HeaderByte", "Read"):
            sp.run([sdk / "lean", "-DwarningAsError=true", "-o", n+".olean", n+".lean"],
                   cwd=extra, env=os.environ | {"LEAN_PATH":os.pathsep.join(map(str,tiers))}, check=True)
    for n, expected in json.load(gzip.open(HERE / "lower.json.gz")).items():
        rel = n.replace(".", "/") + ".olean"
        artifact = next(p / rel for p in tiers if (p / rel).is_file())
        assert sha256(artifact.read_bytes()).hexdigest() == expected, n
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,[w,*tiers])), "PATH":str(sdk)+os.pathsep+os.environ["PATH"]}
    def lean(*args):
        sp.run([sdk / "lean", *args], cwd=w, env=env, check=True)
    for name in ("Suffix", "Planner", "Installed"):
        shutil.copyfile(HERE / (name+".lean"), w / (name+".lean"))
        lean("-DwarningAsError=true", "-o", name+".olean", name+".lean")
    sp.run([sdk / "leanchecker", "Suffix", "Planner", "Installed"], cwd=w, env=env, check=True)
    package = json.loads((SOURCE.parent / "installed-provider.json").read_bytes())["results"]
    src = Path(package["original"]["registered"]) / "libz.so.1"
    new = Path(package["fallback"]["registered"]) / "libz.so.1"
    lean("--run", "Installed.lean", src, new)
    lean("--run", HERE / "Controls.lean")
    lean("-DwarningAsError=true", HERE / "Measure.lean")
    dest = w / "output"
    lean("--run", SOURCE / "Run.lean", "fallback", src, dest, "$ORIGIN/new",
         "sdfjjsa4m5m5pddbg7qqd7zymszfpnm3", "330925", "191")
    assert dest.read_bytes() == new.read_bytes()

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sdk", type=Path)
    opts = ap.add_mutually_exclusive_group(required=True)
    opts.add_argument("--base", type=Path)
    opts.add_argument("--window-tier", nargs="+", type=Path)
    a = ap.parse_args()
    with TemporaryDirectory(prefix="stored-libz-suffix-") as d:
        run(Path(d), a.sdk.resolve(), a.base and a.base.resolve(), [p.resolve() for p in a.window_tier or []])
