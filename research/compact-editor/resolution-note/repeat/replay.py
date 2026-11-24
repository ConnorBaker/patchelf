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
    parser.add_argument("--successor", action="store_true", help="verify the multi-input and symbol-rename command")
    parser.add_argument("--source", type=Path, help="check the deferred law on an already cached original ELF")
    args = parser.parse_args()
    data = json.loads((HERE / "bindings.json").read_text())
    if args.successor:
        successor = json.loads((HERE / "multi-input.json").read_text())
        data["interfaces"].update(successor["interfaces"])
    lib = args.library.resolve()
    for filename, digest in data["interfaces"].items():
        if hashlib.sha256((lib / filename).read_bytes()).hexdigest() != digest:
            raise ValueError(f"ordinary interface mismatch: {filename}")
    with tempfile.TemporaryDirectory(prefix="resolution-repeat-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=f"{work}{os.pathsep}{lib}")
        tool = "Batteries/Tactic/OpenPrivate"
        source = subprocess.check_output(["git", "-C", args.batteries, "show",
                                          data["batteries"] + ":" + tool + ".lean"])
        (work / tool).parent.mkdir(parents=True)
        (work / (tool + ".lean")).write_bytes(source)
        for module in ["Snapshot", "Published"]:
            shutil.copyfile(HERE / (module + ".lean"), work / (module + ".lean"))
        if args.successor:
            subprocess.run(["patch", "--batch", "--fuzz=0", "-s", "Published.lean", HERE / "multi-input.patch"],
                           check=True, cwd=work)
        for module in [tool, "Snapshot", "Published"]:
            subprocess.run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                            "-o", module + ".olean", module + ".lean"], check=True, cwd=work, env=env)
        audit = b"import Published\n#print axioms CommandLaw.build_same\n#print axioms CommandLaw.build_deferred\n"
        subprocess.run(["lean", "--stdin"], input=audit, check=True, cwd=work, env=env)
        if args.source:
            subprocess.run(["lean", "--run", HERE / "Qualify.lean", args.source.resolve()],
                           check=True, cwd=work, env=env)
        if args.kernel:
            subprocess.run(["leanchecker", "--fresh", "Published"], check=True, cwd=work, env=env)

if __name__ == "__main__":
    main()
