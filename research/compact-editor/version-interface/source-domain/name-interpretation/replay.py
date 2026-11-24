"""Check the shared source roster against every prior package publication."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = Path(sp.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("editor", type=Path, help="built unmodified editor and proofs package")
parser.add_argument("--source", default="510192a2d8c95c069348514caa1c2909c4867dd7", help="exact editor source for all module bindings")
parser.add_argument("--packages", type=Path, help="auditwheel capture from forced-stage/prepare.py")
parser.add_argument("--set-cases", type=Path, help="set-inputs from nix-fixup/multiple/set_cases.py")
args = parser.parse_args()
editor = args.editor.resolve()
proofs = editor / "proofs"
frozen = {f.stem: f for f in proofs.glob("*.lean")}
files = [editor / "Main.lean", *editor.glob("Editor/*.lean"), *frozen.values()]
for path in files:
    tracked = sp.check_output(["git", "-C", repo, "show", f"{args.source}:editor/{path.relative_to(editor)}"])
    if tracked != path.read_bytes():
        raise ValueError(f"source mismatch at {path}")
lean_path = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=proofs, text=True).strip()
base_env = os.environ | {"LEAN_PATH": os.pathsep.join(str((proofs / q).resolve()) for q in lean_path.split(os.pathsep))}
native = editor / ".lake/build/bin/patchelf"

def predecessors(work):
    """Use the pinned old declarations verbatim except for unambiguous names/imports."""
    old = lambda m: frozen[m].read_text()
    path = old("PathConstruction").replace("namespace FitPath\n", "namespace FitPath.Prior\n").replace("end FitPath\n", "end FitPath.Prior\n")
    path = re.sub(r"\bfinish\b", "oldFinish", path).replace("theorem names (", "theorem oldNames (").replace("(names req", "(oldNames req")
    (work/"PriorPath.lean").write_text("import PathConstruction\n" + path)
    wheel = old("WheelStage")
    wheel = wheel[:wheel.index("def Delivered")] + wheel[wheel.index("/-- Predict"):]
    wheel = wheel.replace("namespace Wheel\n", "namespace Wheel.Prior\n").replace("end Wheel\n", "end Wheel.Prior\n")
    (work/"PriorWheel.lean").write_text("import WheelStage\n" + wheel)
    file = old("WheelFile")
    first = old("Compound").split("def first (src : ByteArray)", 1)[1].rsplit("end Wheel", 1)[0]
    file = "import PriorPath\nimport PriorWheel\nimport WheelFile\n" + file.split("structure Publication", 1)[0] + "def oldFirst (src : ByteArray)" + first.replace("FitPath.certify", "FitPath.Prior.certify") + "def oldConstruct" + file.split("def construct", 1)[1].replace("← first src", "← oldFirst src").replace("← second mid", "← Prior.second mid")
    (work/"PriorFile.lean").write_text(file)
    nix = old("NixPackage")
    nix = nix[nix.index("variable {m"):nix.index("private abbrev wanted")] + nix[nix.index("def planM "):nix.index("/-- Every unchanged")] + nix[nix.index("def construct "):]
    (work/"PriorNix.lean").write_text("import PriorPath\nimport NixPackage\nopen Editor Header Dynamic CommandLaw\nopen private wanted from NixPackage\nnamespace NixFixup\n" + nix.replace("def planM", "def oldPlanM").replace("FitPath.fitting", "FitPath.Prior.fitting").replace("def construct", "def oldConstruct").replace("← planM", "← oldPlanM"))
    slot = old("Slot")
    slot = slot.split("namespace Fit", 1)[0] + "namespace Fit.Prior\n" + slot[slot.index("private def fittingAction"):]
    (work/"PriorSlot.lean").write_text("import PriorPath\nimport Slot\n" + slot.replace("private def fittingAction", "def oldAction").replace("match fittingAction", "match oldAction").replace("FitPath.fitting", "FitPath.Prior.fitting").replace("end Fit\n", "end Fit.Prior\n"))

with TemporaryDirectory(prefix="patchelf-source-roster-") as temp:
    work = Path(temp)
    env = base_env | {"LEAN_PATH": str(work) + os.pathsep + base_env["LEAN_PATH"]}
    changed = {"Roster", "PathConstruction", "WheelStage"}
    for m in changed:
        shutil.copyfile(frozen[m], work / frozen[m].name)
    sp.run(["patch", "-s", "--fuzz=0", "-p3", "-i", here/"forecast.patch"], cwd=work, check=True)
    accepted = "a4d63af4339ca7c957d87c270c9964f266a4b0d9"
    if args.source == "510192a2d8c95c069348514caa1c2909c4867dd7":
        for path in files:
            source = work/path.name if path.parent == proofs and path.stem in changed else path
            expected = sp.check_output(["git", "-C", repo, "show", f"{accepted}:editor/{path.relative_to(editor)}"])
            if source.read_bytes() != expected:
                raise ValueError(f"integrated source mismatch at {path}")
    dependencies = {m: set(re.findall(r"^import\s+(\w+)", p.read_text(), re.M)) & frozen.keys() for m, p in frozen.items()}
    def build(m):
        sp.run(["lean", "-DwarningAsError=true", "-DmaxHeartbeats=1500000", "-o", m+".olean", m+".lean"], env=env, cwd=work, check=True)
    for m in TopologicalSorter(dependencies).static_order():
        if dependencies[m] & changed:
            changed.add(m)
        if m in changed:
            if not (work / frozen[m].name).exists():
                shutil.copyfile(frozen[m], work / frozen[m].name)
            build(m)
    predecessors(work)
    for m in ("PriorPath", "PriorWheel", "PriorFile", "PriorNix", "PriorSlot"):
        build(m)
    shutil.copyfile(here/"Inclusion.lean", work/"Inclusion.lean")
    build("Inclusion")
    for m in ("Audit", "Inclusion"):
        sp.run(["leanchecker", "--fresh", m], env=env, cwd=work, check=True)
    if args.packages:
        for case in sorted(args.packages.iterdir()):
            sp.run(["lean", "-DwarningAsError=true", here/"Aliases.lean"], cwd=work,
                   env=env | {"ROSTER_SOURCE": str((case/"mid.so").resolve())}, check=True)
        for profile in (base_env, env):
            sp.run(["python3", here.parent/"forced-stage/replay.py", editor, args.packages, "--registered",
                    "--proof-path", profile["LEAN_PATH"]], env=profile, check=True)
    if args.set_cases:
        for profile in (base_env, env):
            sp.run(["lean", here.parents[2]/"raw-provider/nix-fixup/multiple/SetCases.lean"],
                   cwd=proofs if profile is base_env else work, env=profile | {"SET_CASES": str(args.set_cases.resolve())}, check=True)
    print(json.dumps({"source": args.source, "native_sha256": hashlib.sha256(native.read_bytes()).hexdigest(),
                      "modules_rebuilt": sorted(changed), "proof_delta": sum(len((work/frozen[m].name).read_text().splitlines()) -
                      len(frozen[m].read_text().splitlines()) for m in changed)}, sort_keys=True))
