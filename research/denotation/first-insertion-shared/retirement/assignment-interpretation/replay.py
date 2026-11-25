"""Apply the shared name assignment to the published preview and check both complete clients."""
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
release = runpy.run_path(str(HERE.parent/"version-meaning/publication/distribution/replay.py"))
checks = runpy.run_path(str(HERE/"equality.py"))
BASE = checks["BASE"]


def build(work):
    with tarfile.open(fileobj=io.BytesIO(subprocess.check_output(["git","archive",BASE,"editor"],cwd=ROOT))) as data:
        data.extractall(work,filter="data")
    call = release["call"]
    call("git","apply",HERE/"assignment.patch",cwd=work)
    editor = work/"editor"
    local = ROOT/"editor/proofs/.lake/packages/batteries"
    if local.exists():
        batteries = editor/"proofs/.lake/packages/batteries"
        batteries.parent.mkdir(parents=True)
        call("git","clone","--quiet","--no-checkout","--local",local,batteries,cwd=work)
        call("git","checkout","--quiet","4af7237d146261353907b06a01b6f3fc06cfa067",cwd=batteries)
        call("git","remote","set-url","origin","https://github.com/leanprover-community/batteries",cwd=batteries)
    call("lake","build","patchelf",cwd=editor)
    call("sh","proofs/check",cwd=editor)
    for phase in ("verify","verify_offers"):
        stage=work/phase
        stage.mkdir()
        checks[phase](ROOT,editor,stage,release["ENV"])
    return result(editor)


def ablations(editor):
    parts = []
    for file in ("Editor/Dynamic.lean","proofs/FileRealization.lean","proofs/WheelStage.lean"):
        old = subprocess.check_output(["git","show",BASE+":editor/"+file],cwd=ROOT).decode()
        candidate = (editor/file).read_text()
        order,windows = candidate,old
        intervals = {
            "Editor/Dynamic.lean":("private def windows","private def windows","private def Image.editReads"),
            "proofs/WheelStage.lean":("  let win (im","  let ⟨stored⟩","  have execute")}
        if file in intervals:
            left,right,end = intervals[file]
            first = checks["block"](old,left,end)
            second = checks["block"](candidate,right,end)
            order,windows = candidate.replace(second,first),old.replace(first,second)
        variants = {"base":old,"order_only":order,"windows_only":windows,"combined":candidate}
        parts.append({k:[len(v.splitlines()),len(v.encode())] for k,v in variants.items()} | {"file":file})
    return parts


def result(editor):
    assert ablations(editor) == json.loads((HERE/"source-ablations.json").read_text())
    sha=release["sha"]
    compiled=release["cost"](editor)
    predicted = sha(editor/".lake/build/bin/patchelf")
    assert predicted=="d4446d8e4b8c1305bffb7b529ecc4a0a9c37133f1b71afcdaaae0330b5c4da6d"
    baseline=json.loads((HERE.parent/"version-meaning/publication/distribution/result.json").read_text())
    def sums(files):
        return {k:[sum(v[i] for v in group.values()) for i in (0,1)] for k,group in files.items()}
    return dict(base=BASE,previous=baseline["native"],candidate=predicted,old=sums(baseline["files"]),new=sums(compiled),
                patch=sha(HERE/"assignment.patch"),laws=["Editor.Dynamic.assignment_edit_all","Wheel.originalOffers"])


if __name__=="__main__":
    with TemporaryDirectory(prefix="patchelf-shared-assignment-") as tmp:
        print(json.dumps(build(Path(tmp)),indent=2))
