#!/usr/bin/env python3
"""Replay inside a disposable directory with the pinned Lean SDK first on PATH."""
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

PACKET = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git", "-C", PACKET, "rev-parse", "--show-toplevel"], text=True).strip())
REF = "95ebe14bf252314c4acd81690b6769db3a32c7ac"
SDK = "f72c35b3f637c8c6571d353742168ab66cc22c00"
PROOFS = ["Window", "Win", "Rows", "Field", "Acquire", "Selections", "Payload", "Change"]
INPUTS = {
    "guest": "9c6034c3ac86b414bba9603391782a53b8adcd8d11acc17a1beae2e2ddadbaf3",
    "same-blocked": "92ba5cdeb119c22f26bc4729620a04654a74653ab211b817b93ac433aab2a40e",
    "alias": "2e598b7187f8b7beed968b623ed9bb10a52de42bed9fb34f53073095064eb36d",
    "alias-blocked": "054ce8eb0ae18435575f48201ae6bc25bfd0e36a3e2b5c003ba41a6b57ee2fa9",
}


def original(path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{REF}:editor/{path}"])


def cases(work):
    cc = os.environ.get("AARCH64_CC", "cc")
    # GNU ld retains the assembler object basename in STT_FILE. Reproduce that
    # original compiled input, including this otherwise immaterial string.
    subprocess.run([cc, "-fPIE", "-c", PACKET / "guest.s", "-o", "ccaWVHyd.o"], cwd=work, check=True)
    subprocess.run([cc, "-fPIE", "-nostdlib", "-pie", "ccaWVHyd.o",
                    "-Wl,--dynamic-linker=/old/private/path/to/ld-linux-aarch64.so.1", "-o", "guest"],
                   cwd=work, check=True)
    original_bytes = (work / "guest").read_bytes()
    for name, delta, blocked in [("same-blocked", 0, True), ("alias", 65536, False),
                                 ("alias-blocked", 65536, True)]:
        data = bytearray(original_bytes)
        struct.pack_into("<IIQQQQQQ", data, 64, 1, 5, 456 + delta, 456, 456, 7, 7, 65536)
        if blocked:
            for pos in [608, 65536, 456 + delta + 7]:
                if not 456 <= pos < 499:
                    data[pos] = 113
        (work / name).write_bytes(data)
    for name, expected in INPUTS.items():
        if hashlib.sha256((work / name).read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"wrong GNU input {name}")


def replay(work):
    version = subprocess.check_output(["lean", "--version"], text=True)
    if SDK not in version or "4.29.1" not in version:
        raise RuntimeError(f"wrong Lean SDK: {version.strip()}")
    cases(work)
    tree = work / "editor"
    (tree / "Editor").mkdir(parents=True)
    modules = ["Editor/" + n for n in ["Header", "StringPool", "Versions", "Section", "Dynamic", "Interpreter",
                                        "Output", "SearchPath"]] + ["Main"]
    for m in modules:
        (tree / (m + ".lean")).write_bytes(original(m + ".lean"))
    subprocess.run(["patch", "--silent", "-p1", "-i", PACKET / "candidate.patch"], cwd=work, check=True)
    for m in PROOFS:
        shutil.copyfile(PACKET / (m + ".lean"), tree / (m + ".lean"))
    # This audit leaf compares the literal original schema for every file, size,
    # endian-supported row kind, and failure. It has no runtime clients.
    old = original("Editor/Header.lean").decode().split("private def entries ", 1)[1].split("def table (", 1)[0]
    (tree / "WireEq.lean").write_text("import Editor.Header\nnamespace Editor.Header\nprivate def originalEntries "
                                      + old + (PACKET / "original-reader.proof").read_text())
    env = dict(os.environ, LEAN_PATH=str(tree))
    for m in modules + PROOFS + ["WireEq"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", m + ".olean", m + ".lean"],
                       cwd=tree, env=env, check=True)
    for m in ["Change", "WireEq"]:
        subprocess.run(["leanchecker", "--fresh", m], cwd=tree, env=env, check=True)
    subprocess.run(["lean", "-DwarningAsError=true", PACKET / "Audit.lean"], env=env, cwd=tree, check=True)
    result = subprocess.check_output(["lean", "--run", PACKET / "Cases.lean", *INPUTS], cwd=work, env=env)
    if result != (PACKET / "cases.txt").read_bytes():
        raise RuntimeError(result.decode())
    for line in (PACKET / "outputs.sha256").read_text().splitlines():
        digest, name = line.split()
        if hashlib.sha256((work / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"public output mismatch: {name}")
    print(result.decode(), end="")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-strict-shorter-") as scratch:
        replay(Path(scratch))
