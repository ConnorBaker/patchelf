"""Cold-build the selected-source candidate, its inclusion proof and the real package."""
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
package = runpy.run_path(str(HERE.parent / "replay.py"))
ROOT = package["src"]["ROOT"]
SDK = package["src"]["h"]["SDK"]
ENV = os.environ | {"PATH": str(SDK) + ":" + os.environ["PATH"]}
SOURCE = "10bfd8e4e809cff2f68263ddd231ad6f2e920dca"


def call(args, cwd, env=ENV):
    subprocess.run(args, cwd=cwd, env=env, check=True, stdout=sys.stderr)


def extract(work):
    data = subprocess.check_output(["git", "archive", SOURCE, "editor"], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(data)) as tree:
        tree.extractall(work, filter="data")
    return work / "editor"


def snapshot(src):
    def take(a, b):
        at = src.index(a)
        return src[at:src.index(b, at+len(a))]
    body = (take("private def prependBody", "private def Image.keptOperands") +
            take("def prependChecked", "def prependNames") +
            take("def insertNameChecked", "theorem insertName_reads") +
            take("def noDefaultLib (", "theorem noDefaultLib_reads"))
    # Outside the original module private projections need their explicit names.
    for obj, field in [("v","has"), ("v","ps"), ("v","pool"), ("v","active"), ("v","dynamic"),
                       ("v","strtab"), ("v","load"), ("v","references"), ("fresh","references"),
                       ("fresh","keptOperands"), ("v","keptOperands")]:
        form = "Image." + field + " " + obj
        if field not in ("has","references","keptOperands"):
            form = "(" + form + ")"
        body = body.replace(obj + "." + field, form)
    return """import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private E Image Image.active Image.has Image.pool Image.ps Image.dynamic Image.strtab Image.load
  Image.keptOperands Image.references image hasProgram require nameIndex moveTable place sourcePages
  readings observedAt keepDynamicObjects from Editor.Dynamic
namespace Previous
""" + body + "end Previous\n"


def check(work):
    editor = extract(work)
    (work/"Snapshot.lean").write_text(snapshot((editor/"Editor/Dynamic.lean").read_text()))
    for name in ("Inclusion.lean", "Source.lean"):
        shutil.copyfile(HERE/name, work/name)
    shutil.copyfile(HERE.parents[1]/"meaning/JointWords.lean", work/"JointWords.lean")
    (work/"Verified.lean").write_text("import Source\nimport Inclusion\n")
    call(["patch", "-s", "-p1", "-i", HERE/"direct.patch"], editor)
    call(["lake", "build", "patchelf"], editor)
    call([sys.executable, "-B", HERE.parents[1]/"meaning/audit.py", editor], ROOT)
    env = ENV | {"LEAN_PATH": os.pathsep.join(map(str, [work, editor/".lake/build/lib/lean",
                  editor/"proofs/.lake/build/lib/lean", editor/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    for mod in ("Snapshot", "Inclusion", "JointWords", "Source", "Verified"):
        call(["lean", "-o", mod+".olean", mod+".lean"], work, env)
    call(["leanchecker", "--fresh", "Verified"], work, env)
    exe = editor/".lake/build/bin/patchelf"
    prior = package["selected"]
    if not prior.exists() or package["sha"](prior) != package["release"]:
        base = work/"base"
        base.mkdir()
        original = extract(base)
        call(["lake", "build", "patchelf"], original)
        prior = original/".lake/build/bin/patchelf"
    assert package["sha"](prior) == package["release"]
    return evidence(work, exe, prior, env)


def evidence(work, exe, prior, env):
    cost = package["h"]["cost"](exe)
    checks = package["compare"](work, {"selected":prior, "prefix":exe})
    for case in checks["cases"].values():
        released = case["commands"]["selected"]
        new = case["commands"]["prefix"]
        for name, result in released.items():
            if "file" in result or "error" in new[name]:
                assert result == new[name], (name,result,new[name])
    no_spare = checks["cases"]["align-256-spare-0"]["commands"]
    assert "error" in no_spare["selected"]["both"] and "file" in no_spare["prefix"]["both"]
    source = runpy.run_path(str(HERE/"source.py"))
    bounds = source["capacity"](work, exe, prior, package)
    predictions = source["compare"](work, HERE/"Predict.lean", exe, prior, env, package, checks)
    return dict(source_reads=predictions, capacity=bounds, base=SOURCE, old=package["sha"](prior), patch=package["sha"](HERE/"direct.patch"),
                native={key:cost[key] for key in ("sha256","lines","source_bytes")}, package=checks)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-selected-prefix-") as scratch:
        print(json.dumps(check(Path(scratch)), indent=2))
