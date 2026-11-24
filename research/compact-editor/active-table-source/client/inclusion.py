"""Compile both versions of the former file resource in a single verified package environment."""
from pathlib import Path
import runpy
import shutil
import subprocess


def compile_laws(repo, stage, lean_env):
    here = Path(__file__).resolve().parent
    payload = here.parent / "payload"
    generate = runpy.run_path(str(payload / "comparison_source.py"))
    source = generate["SOURCE"]
    old = subprocess.check_output(["git", "-C", repo, "show", f"{generate['ORIGINAL']}:{source}"], text=True)
    (stage / "Previous.lean").write_text(generate["previous_module"](old))
    (stage / "Tail.lean").write_text(generate["tail_module"](old, (stage / source).read_text()))
    package = "research/compact-editor/resolution-note/first-build/affine-resource/ordered-programs/PngPlacement.lean"
    nine = subprocess.check_output(["git", "-C", repo, "show", f"b5a1a742d:{package}"], text=True)
    (stage / "OldPlacement.lean").write_text("import Previous\n" + nine.replace("freshPlace", "Comparison.previous"))
    for module in ("Previous", "Tail", "Agree", "OldPlacement", "NineRows", "PackageInclusion"):
        if module == "Agree":
            shutil.copyfile(payload / "Agree.lean", stage / "Agree.lean")
        elif module in ("NineRows", "PackageInclusion"):
            shutil.copyfile(here / (module + ".lean"), stage / (module + ".lean"))
        subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                       cwd=stage, env=lean_env, check=True)
