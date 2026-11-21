"""Rebuild the two module reverse and its proof on a verified 391 VM product."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--parent-lib", type=Path, required=True)
args = parser.parse_args()
sdk, parent = args.sdk.resolve(), args.parent_lib.resolve()
nodes = json.loads(gzip.decompress((here.parent / "bindings.json.gz").read_bytes()))
receipt = json.loads((here / "binding.json").read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
assert len(nodes) == receipt["parentModules"]
with tempfile.TemporaryDirectory() as tmp:
    lib = Path(tmp) / "lean"
    lib.mkdir()
    env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
    for name, node in nodes.items():
        rel = Path(*name.split("."))
        old, new = parent / rel, lib / rel
        new.parent.mkdir(parents=True, exist_ok=True)
        assert sha(old.with_suffix(".lean")) == node["source"]
        assert all(nodes[key]["artifact"] == value for key, value in node["direct"].items())
        for ext, digest in {".olean":node["artifact"], **node["facets"]}.items():
            src = old.with_suffix(ext)
            assert sha(src) == digest
            if name not in receipt["changed"]:
                new.with_suffix(ext).symlink_to(src)
        if name in receipt["changed"]:
            shutil.copyfile(old.with_suffix(".lean"), new.with_suffix(".lean"))
    (lib.parent / "version").write_bytes(subprocess.check_output(["git","-C",here,"show","39196b7d:version"]))
    subprocess.run(["patch","--quiet","-p1","-i",here / "product.patch"],cwd=lib.parent,check=True)
    shutil.copyfile(here / "Prefix.lean",lib / "Prefix.lean")
    for name, hashes in receipt["changed"].items():
        rel = Path(*name.split("."))
        assert sha(lib / rel.with_suffix(".lean")) == hashes[".lean"]
        subprocess.run(["lean","-DwarningAsError=true","-o",rel.with_suffix(".olean"),rel.with_suffix(".lean")],cwd=lib,env=env,check=True)
        assert sha(lib / rel.with_suffix(".olean")) == hashes[".olean"]
    subprocess.run(["leanchecker","Prefix"],cwd=lib,env=env,check=True)
    subprocess.run([sys.executable,here / "check.py","--lean",sdk / "bin/lean","--old-lib",parent,"--new-lib",lib],check=True)
