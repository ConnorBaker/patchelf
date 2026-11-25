"""Reproduce the normal native, registered proof closure and original-file predictions."""
import io
import json
from pathlib import Path
import re
import runpy
import subprocess
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
test = runpy.run_path(str(HERE / "check.py"))
tools = test["tools"]
ROOT, BASE = test["fixed"]["ROOT"], test["fixed"]["BASE"]
call, sha, env = tools["call"], tools["sha"], tools["ENV"]
BATTERIES = "4af7237d146261353907b06a01b6f3fc06cfa067"


def build(work):
    archive = subprocess.check_output(["git","archive",BASE,"editor"],cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tree:
        tree.extractall(work,filter="data")
    call("git","apply","--check",HERE/"release.patch",cwd=work)
    call("git","apply",HERE/"release.patch",cwd=work)
    editor = work/"editor"
    local = ROOT/"editor/proofs/.lake/packages/batteries"
    if local.exists():
        dest = editor/"proofs/.lake/packages/batteries"
        dest.parent.mkdir(parents=True)
        call("git","clone","--quiet","--local","--no-checkout",local,dest,cwd=work)
        call("git","checkout","--quiet",BATTERIES,cwd=dest)
        call("git","remote","set-url","origin","https://github.com/leanprover-community/batteries",cwd=dest)
    call("lake","build","patchelf",cwd=editor)
    call("sh","proofs/check",cwd=editor)
    return editor


def proof_types(editor):
    old = subprocess.check_output(["git","show",f"{BASE}:editor/proofs/Audit.lean"],cwd=ROOT,text=True)
    new = (editor/"proofs/Audit.lean").read_text()
    signature = r'(unless digest\.startsWith ")[0-9a-f]{64}( " do throwError "callback publication types:)'
    assert re.sub(signature,r"\1<callback types>\2",old)==re.sub(signature,r"\1<callback types>\2",new)
    values = subprocess.check_output(["lake","env","lean",HERE/"Roots.lean"],cwd=editor/"proofs",env=env,text=True)
    return dict(line.split() for line in values.splitlines())


def evidence(work,editor):
    inputs=tools["cost"](editor)
    costs={group:[sum(v[i] for v in files.values()) for i in (0,1)] for group,files in inputs.items()}
    sources={str(p):sha(editor/p) for paths in inputs.values() for p in paths}
    return dict(base=BASE, patch=sha(HERE/"release.patch"), native=sha(editor/".lake/build/bin/patchelf"),
                files=sources, costs=costs, types=proof_types(editor), cases=test["check"](editor,work,True))


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-header-distribution-") as place:
        work=Path(place)
        print(json.dumps(evidence(work,build(work)),indent=2,sort_keys=True))
