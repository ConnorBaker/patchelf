"""Build the 1621 source, apply the selected comparison, kernel-check it, and run the provider package."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],cwd=HERE,text=True).strip())
REV = "1621f48b80cfb7032170476f48c108aba22ed255"
BATT = "4af7237d146261353907b06a01b6f3fc06cfa067"
DENIAL = ROOT/"research/compact-editor/resolution-note/repeat/file-action-wp/FileModeFailure.lean"
BRIDGES = {
    "direct": ("rfl", "Observes.bind"),
    "standard": ("exact ⟨IOMeaning.ensures.run,IOMeaning.ensures.ofRun⟩","IOMeaning.ensures.bind"),
    "library": ("exact IOMeaning.ensures.iff_run","IOMeaning.ensures.bind"),
    "elementary": ("exact IOMeaning.ensures.iff_run","IOMeaning.ensures.bind"),
}
def run(*args, cwd):
    subprocess.run(args,cwd=cwd,check=True)
def archived(name):
    return subprocess.check_output(["git","-C",ROOT,"show",REV+":"+name],text=True)
def quoted_resolver():
    t=archived("editor/Editor/ResolutionSearch.lean")
    old=t[t.index("def resolve "):t.index("def descriptor")].replace("def resolve ","def previous ",1)
    c=archived("editor/Editor/ResolutionCache.lean")
    f="(resolver : List (Nat × ByteArray) → Option (ByteArray → IO Unit) → IO (Except String ByteArray)) "
    concrete=c[c.index("def build "):c.index("/-- Re-elect")].replace("def build ","def withResolver "+f)
    concrete=concrete.replace("ResolutionSearch.descriptor ns trace","resolver ns trace")
    return ("import Main\nimport Batteries.Lean.LawfulMonad\nnamespace Editor.ResolutionSearch\n"
            +old+(HERE/"Resolver.inc").read_text()+"\nnamespace Editor.ResolutionCache\n"
            +concrete+(HERE/"CacheFunction.inc").read_text())
def replay(which,sdk,batteries):
    os.environ["PATH"]=str(sdk)+os.pathsep+os.environ["PATH"]
    assert "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a" in subprocess.check_output(["lean","--version"],text=True)
    with tempfile.TemporaryDirectory(prefix="patchelf-observed-") as temp:
        w=Path(temp)
        with subprocess.Popen(["git","-C",ROOT,"archive",REV,"editor"],stdout=subprocess.PIPE) as archive:
            with tarfile.open(fileobj=archive.stdout,mode="r|") as t: t.extractall(w,filter="data")
            assert not archive.wait()
        e=w/"editor"; p=e/"proofs"; pkg=p/".lake/packages/batteries"
        pkg.mkdir(parents=True)
        run("git","init","-q",cwd=pkg)
        run("git","remote","add","origin","https://github.com/leanprover-community/batteries",cwd=pkg)
        run("git","fetch","--depth=1",batteries,BATT,cwd=pkg)
        run("git","checkout","--detach",BATT,cwd=pkg)
        run("lake","build","patchelf",cwd=e)
        binary=e/".lake/build/bin/patchelf"
        shutil.copy2(binary,w/"before")
        run("git","apply",HERE/"relational.patch",cwd=w)
        if which!="direct": run("git","apply",HERE/(which+".patch"),cwd=w)
        run("lake","build","patchelf",cwd=e)
        run("lake","build",cwd=p)
        bridge,bind=BRIDGES[which]
        (p/"Rows.lean").write_text(quoted_resolver())
        (p/"Resources.lean").write_text((HERE/"Resources.in").read_text().replace("BRIDGE",bridge).replace("BIND",bind))
        for name in ("Rows","Resources"):
            run("lake","env","lean","-DwarningAsError=true","-o",p/(name+".olean"),p/(name+".lean"),cwd=p)
        run("lake","env","lean","-DwarningAsError=true",DENIAL,cwd=p)
        (p/"Review.lean").write_text("import Audit\nimport Resources\nimport Rows\n")
        old=os.environ.get("LEAN_PATH","")
        os.environ["LEAN_PATH"]=str(p)+(os.pathsep+old if old else "")
        run("lake","env","lean","-o","Review.olean","Review.lean",cwd=p)
        run("lake","env","leanchecker","--fresh","Review",cwd=p)
        run(sys.executable,HERE/"scenarios.py",e,w/"before",binary,cwd=w)

if __name__=="__main__":
    variant,sdk,batteries=sys.argv[1:]
    assert variant in BRIDGES
    replay(variant,Path(sdk).resolve(),batteries)
