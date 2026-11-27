"""Build the measured interpreter command in a supplied empty directory, leaving the checkout alone."""
import argparse
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]


def pinned(path, rev):
    return subprocess.check_output(["git", "show", f"{rev}:{path}"], cwd=ROOT)


def build(work, mode, batteries, dependencies=ROOT):
    work.mkdir(exist_ok=True)
    cmd = work / "ReplacementCmd.lean"
    cmd.write_bytes(pinned("theory/ReplacementCmd.lean", "e6bc5b5eb"))
    subprocess.run(["patch", "-s", str(cmd), str(HERE / "ordinary-command.patch")], check=True)
    (work / "lean-toolchain").write_bytes((ROOT / "theory/lean-toolchain").read_bytes())
    retained = pinned((HERE / "Retained.lean").relative_to(ROOT), "1cfea0ea2").decode()
    manifest = f'''name = "interp_comparison"
[[require]]
name = "elf_theory"
path = "{dependencies}/theory"
'''
    if mode == "tactic":
        manifest += f'[[require]]\nname = "batteries"\npath = "{batteries}"\n'
    else:
        body = pinned("editor/Editor/Interpreter.lean", "e6bc5b5eb").decode()
        for declaration in ("owners", "sectionFields"):
            body = body.replace(f"private def {declaration} ", f"def {declaration} ")
        (work / "OwnedInterpreter.lean").write_text(body)
        retained = retained.replace("import Editor.Interpreter", "import OwnedInterpreter")
        retained = retained.replace("import Batteries.Tactic.OpenPrivate\n", "")
        retained = retained.replace("open private owners sectionFields from Editor.Interpreter\n", "")
        manifest += '[[lean_lib]]\nname = "OwnedInterpreter"\n'
    if mode == "format":
        for table in ("s.table.1.pos", "t.1.pos"):
            retained = retained.replace(f"64 ≤ {table}", f"f.headerSize ≤ {table}")
    (work / "Retained.lean").write_text(retained)
    (work / "lakefile.toml").write_text(manifest + '''[[lean_lib]]
name = "Retained"
[[lean_exe]]
name = "interp-comparison"
root = "ReplacementCmd"
moreLeancArgs = ["-Dlean_run_main=editor_run_bytes"]
''')
    subprocess.run(["lake", "build", "interp-comparison"], cwd=work, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["tactic", "exposed", "format"])
    parser.add_argument("work", type=Path)
    parser.add_argument("--batteries", type=Path, default=Path.home() / "Packages/mathlib4/.lake/packages/batteries")
    args = parser.parse_args()
    build(args.work.resolve(), args.mode, args.batteries.resolve())
