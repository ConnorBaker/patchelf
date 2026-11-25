"""Build the distributable patch through normal Lake entries and execute its installed law."""
import hashlib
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
ROOT = HERE.parents[6]
BASE = "5d147ccf3513c13fc20c78b6f4af2b4c7f166661"
NATIVE = "d814a85538017647e37451cacb8589df45725baa8f814d1d05ec93db1c6650b3"
SOURCE = runpy.run_path(str(HERE.parents[1]/"replay.py"))
SDK = SOURCE["h"]["SDK"]
ENV = os.environ | {"PATH":str(SDK)+os.pathsep+os.environ["PATH"]}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def call(*args, cwd, env=ENV):
    subprocess.run(args,cwd=cwd,env=env,check=True,stdout=sys.stderr)


def build(work):
    archive = subprocess.check_output(["git","archive",BASE,"editor"],cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive)) as data:
        data.extractall(work,filter="data")
    call("git","apply","--check",HERE/"release.patch",cwd=work)
    call("git","apply",HERE/"release.patch",cwd=work)
    editor = work/"editor"
    local = ROOT/"editor/proofs/.lake/packages/batteries"
    if local.is_dir():
        directory = editor/"proofs/.lake/packages/batteries"
        directory.parent.mkdir(parents=True)
        call("git","clone","--quiet","--no-checkout","--local",local,directory,cwd=work)
        call("git","checkout","--quiet","4af7237d146261353907b06a01b6f3fc06cfa067",cwd=directory)
        call("git","remote","set-url","origin","https://github.com/leanprover-community/batteries",cwd=directory)
    call("lake","build","patchelf",cwd=editor)
    call("sh","proofs/check",cwd=editor)
    return editor


def cost(editor):
    def closure(target, directory):
        setup = json.loads((directory/".lake/build/ir"/(target+".setup.json")).read_text())
        files = set()
        for module in set(setup["importArts"]) | {target}:
            name = Path(*module.split(".")).with_suffix(".lean")
            for base in (editor,editor/"proofs"):
                if (base/name).exists(): files.add((base/name).relative_to(editor))
        return files
    main = closure("Main",editor)
    registered = closure("Audit",editor/"proofs")
    assert main <= registered
    product = {path.relative_to(editor) for path in (editor/"Editor").rglob("*.lean")} | {Path("Main.lean")}
    proof = {path.relative_to(editor) for path in (editor/"proofs").glob("*.lean")}
    assert registered == product | proof
    groups = dict(native=main,proof=registered-main,build={Path(x) for x in (
        "Editor/output.cpp","lakefile.lean","proofs/lakefile.toml","proofs/lake-manifest.json","proofs/check")})
    return {group:{str(p):[len((editor/p).read_bytes().splitlines()),(editor/p).stat().st_size]
                   for p in sorted(paths)} for group,paths in groups.items()}


def publications(work, editor):
    exe = editor/".lake/build/bin/patchelf"
    assert sha(exe) == NATIVE
    SOURCE["h"]["sources"](work)
    SOURCE["compile_twins"](work)
    cases = work/"cases"
    cases.mkdir()
    request = SOURCE["h"]["REQUEST"]
    chosen = {}
    for subject, text in (("vexe-lld",request),("version-one",request),("version-two",request),
                          ("capacity","/"+"r"*2098)):
        for force in (False,True):
            for explicit in (False,True):
                item = cases/f"{subject}-{int(force)}-{int(explicit)}"
                item.mkdir()
                shutil.copyfile(work/("vexe-lld" if subject == "capacity" else subject),item/"source")
                (item/"path").write_text(text)
                if force: (item/"force").touch()
                if explicit: (item/"explicit").touch()
                chosen[item] = (subject,force,explicit,text)
    predictor = HERE.parents[1]/"replacement/roles/Predict.lean"
    call("lake","env","lean",predictor,cwd=editor/"proofs",env=ENV|{"CALLBACK_ROLE_CASES":str(cases)})
    results = {}
    for item,(subject,force,explicit,text) in chosen.items():
        present = (item/"offer").exists()
        assert present == (subject != "capacity") and (item/"refusal").exists() != present
        options = (["--force-rpath"] if force else []) + (["--page-size","65536"] if explicit else []) + ["--set-rpath",text]
        observed = dict(input=sha(item/"source"), offer=sha(item/"offer") if present else None,
                        refusal=(item/"refusal").exists(), roots=(item/"roots").read_text().splitlines() if present else None)
        for mode in ("quiet","print before","print after"):
            app = item/"app"
            shutil.copyfile(item/"source",app)
            app.chmod(0o755)
            args = (["--print-rpath"] if mode == "print before" else []) + options + (["--print-rpath"] if mode == "print after" else [])
            run = subprocess.run([exe,*args,"app"],cwd=item,capture_output=True,env={"PATH":os.defpath,"LANG":"C"})
            assert run.stdout == (b"" if mode == "quiet" else b"\n")
            if present:
                assert run.returncode == 0 and sha(app) == observed["offer"] and not run.stderr
                assert subprocess.check_output([app],cwd=item) == b"42"
            else:
                assert run.returncode == 1 and sha(app) == observed["input"]
                assert run.stderr == b"patchelf: no suitable startup DYNAMIC mapping\n"
        results[item.name] = observed
    return results


def evidence(work, editor):
    return dict(base=BASE,native=sha(editor/".lake/build/bin/patchelf"),patch=sha(HERE/"release.patch"),
                files=cost(editor),publications=publications(work,editor))


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-callback-distribution-") as tmp:
        work = Path(tmp)
        print(json.dumps(evidence(work,build(work)),indent=2,sort_keys=True))
