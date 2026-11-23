#!/usr/bin/env python3
"""Check the public DEBUG source theorem and five AArch64 GNU controls."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[2]
BASE = "da16ea5772f1754aa837557273ecbf7d6d8436c9"
PROOF = "4d8d17d870ecfea617ac3439f9a2cb766372c54f176e65f5c339380a37a6f73c"
SDK = "f72c35b3f637c8c6571d353742168ab66cc22c00"
DEPENDENCIES = ["Header", "StringPool", "Versions", "Section", "Dynamic"]


def replay(work, editor):
    assert SDK in subprocess.check_output(["lean", "--version"], text=True)
    modules = work / "Editor"
    modules.mkdir()
    for name in DEPENDENCIES:
        data = subprocess.check_output(["git", "-C", ROOT, "show", f"{BASE}:editor/Editor/{name}.lean"])
        (modules / (name + ".lean")).write_bytes(data)
    proof = (ROOT / "editor/Editor/DynamicPrefixProof.lean").read_bytes()
    assert hashlib.sha256(proof).hexdigest() == PROOF
    (modules / "DynamicPrefixProof.lean").write_bytes(proof)
    env = dict(os.environ, LEAN_PATH=str(work))
    for name in DEPENDENCIES + ["DynamicPrefixProof"]:
        base = "Editor/" + name
        subprocess.run(["lean", "-DwarningAsError=true", "-o", base + ".olean", base + ".lean"],
                       cwd=work, env=env, check=True)
    subprocess.run(["leanchecker", "--fresh", "Editor.DynamicPrefixProof"], cwd=work, env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", PACKET / "Audit.lean"], cwd=work, env=env, check=True)
    shutil.copyfile(PACKET / "fixture.c", work / "fixture.c")
    cc = os.environ.get("AARCH64_CC", "cc")
    for n in range(3):
        subprocess.run([cc, "-shared", "-nostdlib", "-fPIC", "fixture.c",
                        f"-Wl,--spare-dynamic-tags={n},-soname,libfixture.so", "-o", f"spare{n}"],
                       cwd=work, check=True)
    subprocess.run([sys.executable, PACKET / "controls.py"], cwd=work, check=True)
    names = ["spare0", "spare1", "spare2", "residual", "present"]
    result = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", PACKET / "Case.lean", *names],
                                     cwd=work, env=env)
    assert result == (PACKET / "cases.txt").read_bytes(), result.decode()
    for line in (PACKET / "hashes.txt").read_text().splitlines():
        wanted, name = line.split()
        assert hashlib.sha256((work / name).read_bytes()).hexdigest() == wanted, name
    if editor:
        for name in ["spare1", "residual", "present"]:
            out = work / (name + ".cli")
            subprocess.run([editor, "--add-debug-tag", "--output", out, name], cwd=work, check=True)
            expected = work / (name if name == "present" else name + ".out")
            assert out.read_bytes() == expected.read_bytes(), name
    print(result.decode(), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--editor", type=Path, help="also compare a built compact file executable")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-debug-source-") as scratch:
        replay(Path(scratch), args.editor.resolve() if args.editor else None)
