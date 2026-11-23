#!/usr/bin/env python3
"""Run the original-only source witness and file CLI on hash-bound distro DSOs."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PACKET = Path(__file__).resolve().parent
CASES = [
    ("libzstd.so.1.5.5", "fe726238b170b83aa83bf1f8a79109b8b61b9eb45234304511d093bbe5f5fb20",
     "a2a240c71166d957810ea777d19f7ec29e20e133d0da9cdfb3981af208b826ec"),
    ("libz.so.1.3", "52a1d5c0cbffb3596c7f0636cb1af8e131e00eb77ff92d1353057d5161d420d3",
     "a7a8f32d4b1802da9b84e9b8e360b2840848e3b7c941b748e6bcae76f2667985"),
]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lib", type=Path, required=True, help="bound Lean module prefix, including DynamicPrefixProof")
    parser.add_argument("--editor", type=Path, required=True, help="built compact file CLI")
    parser.add_argument("--packages", type=Path, default=Path("/usr/lib/aarch64-linux-gnu"))
    args = parser.parse_args()
    lib, editor = args.lib.resolve(), args.editor.resolve()
    for name in ["Dynamic", "DynamicPrefixProof"]:
        print(name, digest(lib / "Editor" / (name + ".olean")), flush=True)
    print("executable", digest(editor), flush=True)
    with tempfile.TemporaryDirectory(prefix="patchelf-installed-debug-") as tmp:
        work = Path(tmp)
        for name, old, new in CASES:
            source = work / name
            shutil.copyfile(args.packages / name, source)
            if digest(source) != old:
                raise RuntimeError(f"unexpected installed original {name}")
            proof = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", PACKET / "Case.lean", name],
                                            cwd=work, env=dict(os.environ, LEAN_PATH=str(lib)), text=True)
            if "old=28 offer=yes setter=true new=29 terminal=(some (0, 0))" not in proof:
                raise RuntimeError(proof)
            normal = work / (name + ".cli")
            subprocess.run([editor, "--add-debug-tag", "--output", normal, source], check=True)
            certified = work / (name + ".out")
            if digest(certified) != new or normal.read_bytes() != certified.read_bytes():
                raise RuntimeError(f"file action and qualified result differ for {name}")
            print(proof.strip(), new)


if __name__ == "__main__":
    main()
