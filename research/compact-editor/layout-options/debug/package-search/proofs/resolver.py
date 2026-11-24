"""Compare the actual two quiet resolver programs, including their IO specialization."""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
registry = runpy.run_path(str(here.parents[3]/"resolution-note/repeat/replay.py"))
release = registry["read_release"]("package-debug")
with tempfile.TemporaryDirectory(prefix="patchelf-quiet-resolution-") as temporary:
    work = Path(temporary)
    lib = registry["current_library"](Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None, work, release)
    for name, digest in release["interfaces"].items():
        registry["checked"](lib/name, digest)
    source = subprocess.check_output(["git", "show", "5badb5b092b76cadb0567cdb87fc52ea9462b493:editor/Editor/ResolutionSearch.lean"],
                                     cwd=registry["REPO"], text=True)
    program = source[source.index("def resolve"):source.index("def descriptor")]
    (work/"Prior.lean").write_text("import Editor.ResolutionSearch\nnamespace Editor.ResolutionSearch.Previous\n"+
                                  program+"end Editor.ResolutionSearch.Previous\n")
    shutil.copyfile(here/"Resolver.lean",work/"Resolver.lean")
    tool = "Batteries/Lean/LawfulMonad"
    (work/tool).parent.mkdir(parents=True)
    (work/(tool+".lean")).write_bytes(subprocess.check_output(["git","-C",
        Path.home()/"Packages/mathlib4/.lake/packages/batteries","show",release["batteries"]+":"+tool+".lean"]))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,lib])))
    for module in [tool,"Prior","Resolver"]:
        subprocess.run(["lean","-DwarningAsError=true","-o",module+".olean",module+".lean"],cwd=work,env=env,check=True)
    subprocess.run(["leanchecker","--fresh","Resolver"],cwd=work,env=env,check=True)
