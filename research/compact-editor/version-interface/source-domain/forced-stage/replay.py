"""Rebuild every proof module under the selected ordinary editor and check the captured wheel inputs."""
import argparse
from graphlib import TopologicalSorter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("editor", type=Path, help="built editor with the registered proof package")
parser.add_argument("packages", type=Path, help="capture directory from prepare.py")
parser.add_argument("--proof-path", help="absolute Lean paths, otherwise derived from the editor's Lake environment")
args = parser.parse_args()
editor = args.editor.resolve()
proofs = editor / "proofs"
if args.proof_path:
    sdk_paths = args.proof_path
else:
    paths = subprocess.check_output(["lake", "-d", "proofs", "env", "printenv", "LEAN_PATH"], cwd=editor, text=True)
    sdk_paths = os.pathsep.join(str((editor / p).resolve()) for p in paths.strip().split(os.pathsep))

with TemporaryDirectory(prefix="patchelf-wheel-law-") as scratch:
    work = Path(scratch)
    for module in proofs.glob("*.lean"):
        shutil.copy(module, work / module.name)
    subprocess.run(["patch", "--fuzz=0", "-s", "OneInput.lean", str(HERE / "force-argv.patch")], cwd=work, check=True)
    sources = sorted(HERE.glob("*.lean"))
    sources += [HERE.parent / "forced-geometry/ForcedGeometry.lean"]
    sources += [HERE.parent / "growing-needed" / (x + ".lean") for x in ("WheelDirectory", "WheelOperands", "WheelStage")]
    modules = [p for p in sources if p.stem != "Probe"]
    for module in modules:
        shutil.copy(module, work / module.name)
    audit = work / "Audit.lean"
    audit.write_text("import WheelFile\n" + audit.read_text() + """
example (b : ByteArray) (file old new path : String) :
    Option (Wheel.Publication b file old new path) := Wheel.construct b file old new path
open Lean in
run_meta do
  unless (← collectAxioms ``Wheel.construct) == #[``propext,``Classical.choice,``Quot.sound] do
    throwError "new file law has an unexpected axiom"
""")
    files = {p.stem: p for p in work.glob("*.lean")}
    graph = {key: set(re.findall(r"^import\s+(\w+)", p.read_text(), re.M)) & files.keys() for key,p in files.items()}
    env = dict(os.environ, LEAN_PATH=scratch + os.pathsep + sdk_paths)
    def run(*argv):
        subprocess.run(argv, check=True, env=env, cwd=work)
    for module in TopologicalSorter(graph).static_order():
        run("lean", "-DwarningAsError=true", "-DmaxHeartbeats=1500000", "-o", module + ".olean", module + ".lean")
    run("leanchecker", "--fresh", "Audit")
    roots = [str((args.packages / f"{n}-{v}").resolve()) for n in ("default","single") for v in ("fresh","resident")]
    (work / "Probe.lean").write_text((HERE / "Probe.lean").read_text() + "\n#eval " + json.dumps(roots) + ".forM checkWheel\n")
    run("lean", "-DwarningAsError=true", "Probe.lean")
    count = lambda f: len(f.read_text().splitlines())
    added = sum(count(f) for f in modules) + count(work / "OneInput.lean") - count(proofs / "OneInput.lean")
    print(f"{len(files)} proof/protocol modules. Added {added} maintained Lean lines excluding Audit and Probe.")
