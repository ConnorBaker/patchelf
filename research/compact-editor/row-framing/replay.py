#!/usr/bin/env python3
"""Rebuild one ordinary product and each independent proof in a disposable directory."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

PACKET = Path(__file__).resolve().parent
ROOT = PACKET.parents[2]
BASE = "38f2f16ec220face9630ad15ada2af64a7fb7426"
PREVIOUS = "4a8a082e948912d7b36c296a15ba70d271adfcc0"
HISTORY = "research/compact-editor/strict-shorter"
PRODUCT = ["Editor/" + n for n in
           ["Header", "StringPool", "Versions", "Section", "Dynamic", "Interpreter", "Stack", "Output", "SearchPath"]] + ["Main"]
SCALAR = "Rights Win Rows Field Acquire Selections Change".split()
INTERVAL = "Rights Win SliceRow Rows Field Acquire Selections Change".split()
BLOCKS = "Rights Win SliceRow ResizeRow Fields Acquire Selections Change".split()


def blob(ref, path):
    return subprocess.check_output(["git", "-C", ROOT, "show", f"{ref}:{path}"])


def old(name):
    return blob(PREVIOUS, f"{HISTORY}/{name}")


def build(work, bench):
    recipe = {"__name__": "pinned_readers", "__file__": str(ROOT / HISTORY / "replay.py")}
    exec(compile(old("replay.py"), "strict-shorter/replay.py", "exec"), recipe)
    if recipe["SDK"] not in subprocess.check_output(["lean", "--version"], text=True):
        raise RuntimeError("use the pinned Lean 4.29.1 SDK on PATH")
    recipe["PACKET"] = work
    (work / "guest.s").write_bytes(old("guest.s"))
    recipe["cases"](work)
    originals = list(recipe["INPUTS"])
    subprocess.run([sys.executable, PACKET / "overflow.py"], cwd=work, check=True)
    if hashlib.sha256((work / "overflow").read_bytes()).hexdigest() != "e388d160e400c87fab4da2cb4257b5054ecff1722714deed0af5a3250b208635":
        raise RuntimeError("overflow source hash mismatch")

    def apply(folder, patch):
        subprocess.run(["patch", "-s", "-p1", "-i", PACKET / patch], cwd=folder, check=True)

    def compile_modules(folder, names, env):
        for name in names:
            subprocess.run(["lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                           cwd=folder, env=env, check=True)

    product = work / "product"
    (product / "Editor").mkdir(parents=True)
    for name in PRODUCT:
        (product / (name + ".lean")).write_bytes(blob(BASE, f"editor/{name}.lean"))
    apply(product, "product.patch")
    env = dict(os.environ, LEAN_PATH=str(product))
    compile_modules(product, PRODUCT, env)
    ordinary = sum(len((product / (n + ".lean")).read_bytes().splitlines()) for n in PRODUCT)
    assert ordinary == 2059
    (work / "Cases.lean").write_bytes(old("Cases.lean"))
    (work / "many").write_bytes(many((work / "guest").read_bytes()))

    for label, modules, count in [("scalar", SCALAR, 299), ("interval", INTERVAL, 348), ("blocks", BLOCKS, 344)]:
        folder = work / label
        folder.mkdir()
        for n in SCALAR:
            (folder / (n + ".lean")).write_bytes(old(("Window" if n == "Rights" else n) + ".lean"))
        apply(folder, "scalar.patch")
        if label != "scalar":
            apply(folder, "interval.patch" if label == "interval" else "changed-rows.patch")
        assert sum(len((folder / (n + ".lean")).read_bytes().splitlines()) for n in modules) == count
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [folder, product])))
        compile_modules(folder, modules, env)
        audited = list(modules)
        if label == "interval":
            for file in ["Inclusion.lean", "LicenseEq.lean"]:
                shutil.copyfile(PACKET / file, folder / file)
            (folder / "Historic.lean").write_text(old("Window.lean").decode().replace("Editor.Source", "Editor.Legacy"))
            (folder / "PrefixAudit.lean").write_bytes((product / "Editor/Interpreter.lean").read_bytes() +
                                                      (PACKET / "prefix.proof").read_bytes())
            extra = ["Historic", "LicenseEq", "Inclusion", "PrefixAudit"]
            # PrefixAudit re-elaborates the literal product file in a separate module
            # to unfold its private prefix function. Check it on its own to avoid
            # importing the same unqualified product declarations twice.
            compile_modules(folder, extra, env)
            for name in extra[1:]:
                subprocess.run(["leanchecker", "--fresh", name], cwd=folder, env=env, check=True)
            audited += extra[:-1]
            cmp = subprocess.check_output(["lean", "--run", PACKET / "Cmp.lean", *originals], cwd=work, env=env)
            if sum(x.endswith(b"true true") for x in cmp.splitlines()) != 10:
                raise RuntimeError(cmp.decode())
        subprocess.run(["leanchecker", "--fresh", "Change"], cwd=folder, env=env, check=True)
        audit = old("Audit.lean").decode()
        audit = audit.replace("import WireEq", "\n".join(f"import {n}" for n in audited if n != "Change"))
        a, b = audit.index("  let modules :="), audit.index("  let mut count")
        names = audited + [x.replace("/", ".") for x in PRODUCT]
        audit = audit[:a]+"  let modules := #["+ ", ".join("`"+n for n in names)+"]\n"+audit[b:]
        (folder / "Audit.lean").write_text(audit)
        subprocess.run(["lean", "-DwarningAsError=true", "Audit.lean"], cwd=folder, env=env, check=True)
        if label == "interval":
            # The two prefix laws share a module with a second elaboration of the
            # literal interpreter. Isolate it from Main's identically named definitions.
            source = "import Lean\nimport PrefixAudit\n" + audit[audit.index("open Lean Elab Command"):]
            start, end = source.index("  let modules :="), source.index("  let mut count")
            source = source[:start] + "  let modules := #[`PrefixAudit]\n" + source[end:]
            (folder / "PrefixCheck.lean").write_text(source)
            subprocess.run(["lean", "-DwarningAsError=true", "PrefixCheck.lean"], cwd=folder, env=env, check=True)
        result = subprocess.check_output(["lean", "--run", work / "Cases.lean", *originals], cwd=work, env=env)
        if result != old("cases.txt"):
            raise RuntimeError(result.decode())
        for line in old("outputs.sha256").decode().splitlines():
            digest, name = line.split()
            if hashlib.sha256((work / name).read_bytes()).hexdigest() != digest:
                raise RuntimeError(name)
        if label != "scalar":
            test = (PACKET / "RowCase.lean").read_text()
            if label == "blocks":
                test = test.replace("Source.checkedRow true src", "Source.checkedRow src")
            (folder / "RowCase.lean").write_text(test)
            rows = subprocess.check_output(["lean", "--run", folder / "RowCase.lean", "guest"], cwd=work, env=env)
            assert rows.count(b"retained=true") == 2
            assert rows.count(b"accepted=true") == (2 if label == "interval" else 0)
        overflow = subprocess.check_output(["lean", "--run", work / "Cases.lean", "overflow"], cwd=work, env=env)
        assert overflow.count(b"source admitted") == 3 and overflow.count(b"offset=131068") == 3
        print(f"{label}: {ordinary}+{count}={ordinary+count}; ten qualifications, eleven matching public files", flush=True)
        if bench:
            for file in ["guest", "many"]:
                subprocess.run(["lean", "--run", PACKET / "Bench.lean", file, "40"], cwd=work, env=env, check=True)


def many(data):
    """Append 500 legal null sections to the existing GNU section table."""
    result = bytearray(data)
    start, = struct.unpack_from("<Q", data, 40)
    stride, count = struct.unpack_from("<HH", data, 58)
    end = start + count * stride
    result.extend(data[start:end] + bytes(500 * stride))
    struct.pack_into("<Q", result, 40, len(data))
    struct.pack_into("<H", result, 60, count + 500)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", action="store_true", help="print elapsed VM nanoseconds and size checksum")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="patchelf-row-framing-") as directory:
        build(Path(directory), args.bench)
