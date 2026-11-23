#!/usr/bin/env python3
"""Check the public DEBUG source theorem and the AArch64 GNU controls."""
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
BASE = "180ed9b8b5a6527217601eea9a3f1c13ed440940"
PROOFS = {"f6e357bf09249d7ddf7c152bb4120277161f35ebcae55468c3ec77c4eb0b427f",
          "32fb0587084222410c6585facbd1a9fa5cbd80e5db13d6cbd67c411bcd0c9d59",
          "a50405863ee81b4f22edc086d291f7f7199c4de4b840dcbe4ff4f8d418b0107e"}
SDK = "f72c35b3f637c8c6571d353742168ab66cc22c00"
DEPENDENCIES = ["Header", "StringPool", "Versions", "Section", "Dynamic"]


def replay(work, editor, product):
    assert SDK in subprocess.check_output(["lean", "--version"], text=True)
    modules = work / "Editor"
    modules.mkdir()
    ref = None if product == "WORKTREE" else subprocess.check_output(
        ["git", "-C", ROOT, "rev-parse", product], text=True).strip()
    for name in DEPENDENCIES:
        source = f"editor/Editor/{name}.lean"
        data = (ROOT / source).read_bytes() if ref is None else subprocess.check_output(
            ["git", "-C", ROOT, "show", f"{ref}:{source}"])
        (modules / (name + ".lean")).write_bytes(data)
    print("Product", ref or "WORKTREE", "Dynamic", hashlib.sha256((modules / "Dynamic.lean").read_bytes()).hexdigest(), flush=True)
    source = "editor/Editor/DynamicPrefixProof.lean"
    # The initial typed product predates its separately recorded public proof.
    proof_ref = "bc89aae76" if ref == "7855b13f3ddab8ba5c7b3f57f70858f3743c79f7" else ref
    proof = (ROOT / source).read_bytes() if proof_ref is None else subprocess.check_output(
        ["git", "-C", ROOT, "show", f"{proof_ref}:{source}"])
    assert hashlib.sha256(proof).hexdigest() in PROOFS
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
    names = ["spare0", "spare1", "spare2", "residual", "present", "dormant", "readonly"]
    result = subprocess.check_output(["lean", "-DwarningAsError=true", "--run", PACKET / "Case.lean", *names],
                                     cwd=work, env=env)
    expected = (PACKET / "cases.txt").read_bytes()
    if b'private inductive StartupValue' in (modules / "Dynamic.lean").read_bytes():
        expected = expected.replace(b"shared or read-only debugger slot", b"read-only startup slot")
    assert result == expected, result.decode()
    for line in (PACKET / "hashes.txt").read_text().splitlines():
        wanted, name = line.split()
        assert hashlib.sha256((work / name).read_bytes()).hexdigest() == wanted, name
    if editor:
        for name in ["spare1", "spare2", "residual", "present", "dormant"]:
            out = work / (name + ".cli")
            subprocess.run([editor, "--add-debug-tag", "--output", out, name], cwd=work, check=True)
            expected = work / (name if name == "present" else name + ".out")
            assert out.read_bytes() == expected.read_bytes(), name
        for name in ["spare0", "readonly"]:
            out = work / (name + ".cli")
            out.write_bytes(b"existing output")
            denied = subprocess.run([editor, "--add-debug-tag", "--output", out, name],
                                    cwd=work, capture_output=True)
            assert denied.returncode and out.read_bytes() == b"existing output", name
    print(result.decode(), end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--editor", type=Path, help="also compare a built compact file executable")
    parser.add_argument("--product", default=BASE, help="Git revision, or WORKTREE for current checked-out sources")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-debug-source-") as scratch:
        replay(Path(scratch), args.editor.resolve() if args.editor else None, args.product)
