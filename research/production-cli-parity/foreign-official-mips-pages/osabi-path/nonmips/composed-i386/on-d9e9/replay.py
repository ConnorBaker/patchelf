"""Recover only Flags' affected reverse dependencies, then run the checked callers."""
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

HERE = Path(__file__).resolve().parent
OLD = HERE.parents[2] / "candidate"
DISPATCH = HERE.parents[2] / "source-public/joint-main/source/GroupDispatch.lean"
D9 = "d9e9a3d886130cb6415f506c7683824bd074c45b"
RESEARCH = ("Mips", "GroupDispatch", "I386Entry")

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def source(path):
    return subprocess.check_output(["git", "-C", HERE, "show", D9 + ":" + path])

def run(argv, lib, sdk):
    env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + ":" + os.environ["PATH"])
    subprocess.run(argv, cwd=lib, env=env, check=True)

def compile_module(module, lib, sdk):
    path = Path(*module.split("."))
    run(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path.with_suffix(".lean")], lib, sdk)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("sdk", "parent-lib"):
        ap.add_argument("--" + name, type=Path, required=True)
    args = ap.parse_args()
    sdk, original = args.sdk.resolve(), args.parent_lib.resolve()
    prior = json.loads(gzip.decompress((OLD / "bindings.json.gz").read_bytes()))
    expected = json.loads((HERE / "bindings.json").read_text())
    flags = source("lean/Patchelf/CLI/Flags.lean").decode()
    old = flags[flags.index("def mipsOsAbiPath "):flags.index("def flagFile ")]
    assert old.replace("def mipsOsAbiPath ", "def previousMips ", 1) in (HERE/"Mips.lean").read_text()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "version").write_bytes(source("version"))
        for phase in ("base", "selected"):
            lib = work / phase
            donor = original if phase == "base" else work / "base"
            changed = expected[phase]
            for name, row in prior.items():
                rel = Path(*name.split("."))
                old, new = donor / rel, lib / rel
                new.parent.mkdir(parents=True, exist_ok=True)
                for ext, digest in {".lean":row["source"], ".olean":row["artifact"], **row["facets"]}.items():
                    src = old.with_suffix(ext)
                    if phase == "base":
                        assert sha(src) == digest, src
                    if name not in changed:
                        new.with_suffix(ext).symlink_to(src)
                    elif ext == ".lean":
                        data = source("lean/" + str(rel.with_suffix(ext))) if phase == "base" else src.read_bytes()
                        new.with_suffix(ext).write_bytes(data)
                assert all(prior[n]["artifact"] == v for n, v in row["direct"].items())
            if phase == "selected":
                # Strip both a/ and lean/ when applying the packaged Git patch.
                subprocess.run(["patch", "--silent", "-p2", "-i", HERE/"product.patch"],cwd=lib,check=True)
            for name, hashes in changed.items():
                compile_module(name, lib, sdk)
                path = lib.joinpath(*name.split("."))
                assert all(sha(path.with_suffix(ext)) == value for ext, value in hashes.items())
        for name in RESEARCH:
            dest = lib / (name + ".lean")
            shutil.copyfile(DISPATCH if name=="GroupDispatch" else HERE/dest.name, dest)
            compile_module(name, lib, sdk)
            run(["leanchecker", name], lib, sdk)
            for ext, digest in expected["theorems"][name].items():
                assert sha(dest.with_suffix(ext)) == digest
        subprocess.run([sys.executable, HERE/"cases.py", "--lean", sdk/"bin/lean",
                        "--base", work/"base", "--selected", lib], check=True)

if __name__ == "__main__":
    main()
