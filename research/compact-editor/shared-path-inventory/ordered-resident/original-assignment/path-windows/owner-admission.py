"""Replay earlier admissions and the elected named, linked and package consumers."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

packet = Path("research/compact-editor/shared-path-inventory/ordered-resident/original-assignment/path-windows")
parent = "0294d753df528212a225b3595c1441b82a4ca3ea"
product = "392703b1941fe471ac03553830d08214620cf00a"
here = Path(__file__).resolve().parent


def prior(repo, work):
    def source(path):
        return subprocess.check_output(["git", "-C", repo, "show", parent + ":" + str(path)], text=True)

    def module(name):
        return source(Path("editor/proofs") / (name + ".lean"))

    def between(s, first, last):
        return s[s.index(first):s.index(last, s.index(first))]

    named = module("Named")
    text = "import Slot\nimport RemoveSource\nimport NixPackage\n"
    text += between(named, "open Editor", "/-- The two named").replace("namespace Fit.Named", "namespace BeforeNamed") + "end BeforeNamed\n"
    names = module("FittingNames")
    text += between(names, "open Editor", "deriving instance") + "namespace FitPath\n"
    text += names[names.index("/-- Frame"):].replace("def fittingNames", "def beforeNames").replace("Fit.Named.both", "BeforeNamed.both")
    construction = module("PathConstruction")
    text += "namespace FitPath\n" + construction[construction.index("/-- The default"):].replace("def assignment", "def beforeAssignment").replace("← fittingNames", "← beforeNames").replace("def fitting ", "def beforeFitting ").replace("← assignment", "← beforeAssignment")
    slot = module("Slot")
    text += "open private prepareInput from FirstPath\nnamespace Fit\n" + slot[slot.index("private def fittingAction"):].replace("private def fittingAction", "def beforeAction").replace("match fittingAction", "match beforeAction").replace("FitPath.assignment", "FitPath.beforeAssignment").replace("qualifiedAction", "beforeOrdered").replace("def qualify ", "def beforeQualify ")
    package = module("NixPackage")
    text += "namespace NixFixup\nopen private NixFixup.wanted from NixPackage\n"
    text += between(package, "variable {m", "private abbrev wanted")
    text += between(package, "def planM ", "/-- Every unchanged input").replace("def planM ", "def beforePlan ").replace(":= wanted", ":= NixFixup.wanted").replace("FitPath.assignment", "FitPath.beforeAssignment")
    text += package[package.index("def construct "):].replace("def construct ", "def beforeConstruct ").replace("← planM", "← beforePlan")
    fixup = module("NixFixup")
    text += "namespace NixFixup\n" + fixup[fixup.index("def fromOriginal"):].replace("def fromOriginal", "def beforeFrom").replace("Fit.qualifiedAction", "Fit.beforeOrdered")
    history = source("research/compact-editor/raw-provider/nix-fixup/multiple/inclusion/NixAdmission.lean")
    text += between(history, "namespace NixFixup", "def priorResult")
    text += between(history, "private def Positive", "theorem allPrevious") + "end NixFixup\n"
    (work / "OwnerPrior.lean").write_text(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path, help="editor sources at the product revision")
    parser.add_argument("--repository", type=Path, default=here, help="Git repository or subdirectory")
    parser.add_argument("--packages", action="store_true")
    args = parser.parse_args()
    repo = Path(subprocess.check_output(["git", "-C", args.repository, "rev-parse", "--show-toplevel"], text=True).strip())
    editor = args.editor.resolve()
    sources = subprocess.check_output(["git","-C",repo,"ls-tree","-r","--name-only",product,"editor"],text=True).splitlines()
    for file in sources:
        if file.endswith((".lean",".cpp",".toml","/lean-toolchain","/lake-manifest.json","/check")):
            expected = subprocess.check_output(["git","-C",repo,"show",product+":"+file])
            assert (editor/Path(file).relative_to("editor")).read_bytes() == expected, file
    env = dict(os.environ)
    env.pop("LEAN_PATH", None)
    subprocess.run(["./proofs/check"],cwd=editor,env=env,check=True)
    search = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=editor/"proofs",env=env,text=True).strip()
    with tempfile.TemporaryDirectory(prefix="patchelf-owner-admission-") as directory:
        work = Path(directory)
        prior(repo,work)
        shutil.copyfile(here/"OwnerAdmission.lean",work/"OwnerAdmission.lean")
        build = env | {"LEAN_PATH": str(work)+os.pathsep+search}
        for name in ("OwnerPrior","OwnerAdmission"):
            subprocess.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000","-o",name+".olean",name+".lean"],cwd=work,env=build,check=True)
        subprocess.run(["leanchecker","--fresh","OwnerAdmission"],cwd=work,env=build,check=True)
        if args.packages:
            subprocess.run(["lake","build","patchelf"],cwd=editor,env=env,check=True)
            packages = work/"packages"
            packages.mkdir()
            fixture = packet/"published-packages.py"
            revision = "335f19a62f53acbfcf339016bfb8e9f4d3aaf9d9"
            source = subprocess.check_output(["git","-C",repo,"show",revision+":"+str(fixture)])
            for dep in ["editor/tests/named_paths.py","editor/tests/comparison.py","tests/shared-rpath.c"]:
                assert (repo/dep).read_bytes() == subprocess.check_output(["git","-C",repo,"show",revision+":"+dep]), dep
            package_tests = {"__file__":str(repo/fixture), "__name__":"published_packages"}
            exec(compile(source, str(repo/fixture), "exec"),package_tests)
            package_tests["check"](editor,packages,None)
            subprocess.run(["lean","-DwarningAsError=true","-DmaxHeartbeats=200000",here/"OwnerCases.lean"],cwd=work,
                           env=build | {"PACKAGE":str(packages)},check=True)


if __name__ == "__main__":
    main()
