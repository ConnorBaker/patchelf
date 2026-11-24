"""Cold-check the exact allocator inclusion against the selected source and the ordinary candidate patch."""
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
repo = here.parents[3]
selected = "392703b1941fe471ac03553830d08214620cf00a"
module = Path("editor/Editor/Dynamic.lean")
patch = here.parent / "owner-case/nominal.patch"


def allocator(source):
    begin = source.index("def freshPlace ")
    return source[begin:source.index("\nprivate def ", begin)]


def generate(stage, original, candidate):
    source = allocator(original)
    pre, rest = source.split("  let phtVA :=")
    _, rest = rest.split("  for (area,va)", 1)
    loop, tail = rest.split("  let strAlign :=", 1)
    loop = "  for (area,va)" + loop
    generic = pre.replace("def freshPlace", "def generic (dispatch : Dispatch)")
    generic += "  dispatch ps f base pht fun phtVA => do\n"
    generic += "\n".join("  " + line for line in ("  let strAlign :=" + tail).splitlines())
    text = (here / "Lift.lean.in").read_text()
    for marker, body in [("ORIGINAL MAPPING LOOP", loop),
                         ("ORIGINAL ALLOCATOR PARAMETERIZED BY DISPATCH", generic),
                         ("CANDIDATE ALLOCATOR", allocator(candidate).replace("def freshPlace", "def candidate"))]:
        hole = "-- INSERT " + marker
        assert text.count(hole) == 1
        text = text.replace(hole, body)
    (stage / "Lift.lean").write_text(text)


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


if sys.argv[1:] not in ([], ["--publication"]):
    raise SystemExit("usage: replay.py [--publication]")
publication = bool(sys.argv[1:])

with tempfile.TemporaryDirectory(prefix="patchelf-load-owner-law-") as tmp:
    stage = Path(tmp)
    archive = subprocess.check_output(["git", "-C", repo, "archive", selected, "editor"])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tree:
        tree.extractall(stage, filter="data")
    proofs = stage / "editor/proofs"
    deps = proofs / ".lake/packages/batteries"
    deps.parent.mkdir(parents=True)
    rev = json.loads((proofs / "lake-manifest.json").read_text())["packages"][0]["rev"]
    run("git", "clone", "-q", "--shared", repo / "editor/proofs/.lake/packages/batteries", deps)
    run("git", "-C", deps, "checkout", "-q", "--detach", rev)
    target = "+Editor.ResolutionNote" if publication else "+Editor.Dynamic"
    run("lake", "build", "+Batteries.Tactic.OpenPrivate", target, cwd=proofs)
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=proofs, text=True).strip()
    env = os.environ | {"LEAN_PATH": str(stage) + ":" + path}
    proposed = stage / "proposed"
    (proposed / module).parent.mkdir(parents=True)
    shutil.copyfile(stage / module, proposed / module)
    run("git", "apply", patch, cwd=proposed)
    generate(stage, (stage / module).read_text(), (proposed / module).read_text())
    scope = {"cwd": stage, "env": env}
    shutil.copyfile(here / "ActiveTable.lean", stage / "ActiveTable.lean")
    for name in ["ActiveTable", "Lift"]:
        run("lean", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean", **scope)
    run("leanchecker", "--fresh", "Lift", **scope)
    run(sys.executable, "-B", here / "files.py", **scope)
    if publication:
        run(sys.executable, "-B", here.parent / "owner-case/publication.py", stage, **scope)
        run("lean", "-DwarningAsError=true", "-o", "Publish.olean", "Publish.lean", **scope)
        run("leanchecker", "--fresh", "Publish", **scope)
