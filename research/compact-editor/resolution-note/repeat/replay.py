"""Recheck the finite source implication on the pinned ordinary Main interface."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="pinned editor/.lake/build/lib/lean")
    parser.add_argument("batteries", type=Path, help="Git checkout with Batteries v4.29.1")
    parser.add_argument("--kernel", action="store_true")
    revision = parser.add_mutually_exclusive_group()
    revision.add_argument("--successor", action="store_true", help="verify the d1d50fec3 multi-input command")
    revision.add_argument("--clear-nodeflib", action="store_true", help="verify the clear-version, NODEFLIB and informational-option command")
    revision.add_argument("--one-input", action="store_true", help="check the two selected file clients")
    revision.add_argument("--generic", action="store_true", help="check the same two clients using the generic single-file theorem")
    releases = ["package-paths", "empty-elements"]
    revision.add_argument("--package-paths", dest="release", action="store_const", const="package-paths",
                          help="check the split-debug and class-aware SHRINK release")
    revision.add_argument("--release", choices=releases, help="verify the selected package command and five proofs")
    parser.add_argument("--source", type=Path, help="check the deferred law on an already cached original ELF")
    args = parser.parse_args()
    data = json.loads((HERE / "bindings.json").read_text())
    paired = args.one_input or args.generic or args.release
    patches = ["multi-input"] if args.successor or args.clear_nodeflib or paired else []
    if args.clear_nodeflib or paired:
        patches.append("clear-nodeflib")
    for revision_name in patches:
        manifest = json.loads((HERE / (revision_name + ".json")).read_text())
        data["interfaces"].update(manifest["interfaces"])
    if args.release:
        release = {}
        for name in releases[:releases.index(args.release) + 1]:
            release.update(json.loads((HERE / (name + ".json")).read_text()))
            data["interfaces"].update(release["interfaces"])
    if paired:
        patches.append("one-input")
    lib = args.library.resolve()
    with tempfile.TemporaryDirectory(prefix="resolution-repeat-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=str(work))
        for filename, digest in data["interfaces"].items():
            contents = (lib / filename).read_bytes()
            if hashlib.sha256(contents).hexdigest() != digest:
                raise ValueError(f"ordinary interface mismatch: {filename}")
            (work / filename).parent.mkdir(parents=True, exist_ok=True)
            (work / filename).write_bytes(contents)
        tool = "Batteries/Tactic/OpenPrivate"
        source = subprocess.check_output(["git", "-C", args.batteries, "show",
                                          data["batteries"] + ":" + tool + ".lean"])
        (work / tool).parent.mkdir(parents=True)
        (work / (tool + ".lean")).write_bytes(source)
        modules = (["OneInput"] if paired else []) + ["Snapshot", "Published"]
        for module in modules:
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        for revision_name in patches:
            subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "Published.lean", HERE / (revision_name + ".patch")],
                           check=True, cwd=work)
        if paired:
            costs = json.loads((HERE / "file-clients.json").read_text())
            proof = "Editor/DynamicPrefixProof"
            source_path = HERE.parents[3] / "editor" / (proof + ".lean")
            if hashlib.sha256(source_path.read_bytes()).hexdigest() != costs["proof_source_sha256"]:
                raise ValueError("changed-file source theorem mismatch")
            shutil.copyfile(source_path, work / (proof + ".lean"))
            shutil.copyfile(HERE.parents[1] / "package-options/FlagFile.lean", work / "FlagFile.lean")
            if args.generic:
                subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "-p0", "-i", HERE / "generic.patch"],
                               cwd=work, check=True)
            modules.append("FlagFile")
            if {m: len((work / (m + ".lean")).read_text().splitlines()) for m in modules} != costs["generic" if args.generic else "selected"]:
                raise ValueError("proof-client measurement mismatch")
            modules.insert(0, proof)
        if args.release:
            source = HERE.parents[1] / "clear-version/ClearedWord.lean"
            if hashlib.sha256(source.read_bytes()).hexdigest() != release["cleared_word_sha256"]:
                raise ValueError("ordinal proof source mismatch")
            shutil.copyfile(source, work / source.name)
            modules.append("ClearedWord")
        for module in [tool, *modules]:
            subprocess.run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                            *(["-Dcbv.warning=false"] if module == "ClearedWord" else []),
                            "-o", module + ".olean", module + ".lean"], check=True, cwd=work, env=env)
        audit = "import Published\n" + ("import FlagFile\n" if paired else "")
        roots = ["build_same", "build_deferred"] + (["noDefaultLib_existing"] if paired else [])
        audit += "import ClearedWord\n" if args.release else ""
        roots = ["CommandLaw." + r for r in roots]
        if args.release:
            roots += ["CommandLaw.printBefore", "selected_word"]
        (work / "Audit.lean").write_text(audit + "".join(f"#print axioms {r}\n" for r in roots))
        subprocess.run(["lean", "-o", "Audit.olean", "Audit.lean"], check=True, cwd=work, env=env)
        if args.source:
            subprocess.run(["lean", "--run", HERE / "Qualify.lean", args.source.resolve()],
                           check=True, cwd=work, env=env)
        if args.kernel:
            subprocess.run(["leanchecker", "--fresh", "Audit"], check=True, cwd=work, env=env)

if __name__ == "__main__":
    main()
