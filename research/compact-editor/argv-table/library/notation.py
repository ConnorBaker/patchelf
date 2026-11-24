"""Compile the two Main sources using copied Lake recipe inputs; upstream objects are read-only."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile


parser = argparse.ArgumentParser()
parser.add_argument("root", type=Path, help="selected 6e2c9c9 with a normal Lake build")
parser.add_argument("--dump", type=Path, help="capture the two scratch executables for a comparison")
args = parser.parse_args()
root = args.root.resolve()
editor = root / "editor"
build = editor / ".lake/build"
packet = Path(__file__).resolve().parent
baseline = subprocess.check_output(["git", "-C", root, "show", "6e2c9c9f8:editor/Main.lean"])
assert baseline == (editor / "Main.lean").read_bytes()


def trace(path):
    return shlex.split(json.loads((build / path).read_text())["log"][0]["message"].removeprefix(".> "))


def describe(path):
    b = path.read_bytes()
    return dict(bytes=len(b), sha256=hashlib.sha256(b).hexdigest())


env = os.environ | {"LEAN_PATH": str(build / "lib/lean")}
compile_lean = trace("lib/lean/Main.trace")
compile_c = trace("ir/Main.c.o.export.trace")
link = trace("bin/patchelf.trace")
response = (build / "bin/patchelf.rsp").read_text()
obj = build / "ir/Main.c.o.export"
out = {"source": "6e2c9c9f83f2262b1441191a0618f1922251935f"}
with tempfile.TemporaryDirectory() as workspace:
    for version in ("baseline", "notation"):
        work = Path(workspace) / version
        unit = work / "editor"
        unit.mkdir(parents=True)
        src = unit / "Main.lean"
        src.write_bytes(baseline)
        if version == "notation":
            subprocess.run(["git", "apply", packet / "notation.patch"], cwd=work, check=True)
        subprocess.run([compile_lean[1], "-DwarningAsError=true", "Main.lean", "-o", "Main.olean",
                        "-c", "Main.c", "--setup", str(build / "ir/Main.setup.json")],
                       cwd=unit, env=env, check=True)
        flags = compile_c[:]
        flags[3:5] = ["Main.o", "Main.c"]
        subprocess.run(flags, cwd=unit, check=True)
        (unit / "link.rsp").write_text(response.replace(str(obj), str(unit / "Main.o")))
        subprocess.run([link[0], "-o", "patchelf", "@link.rsp"], cwd=unit, check=True)
        out[version] = {name: describe(unit / name) for name in ("Main.lean", "Main.c", "Main.o", "patchelf")}
        out[version]["source_lines"] = len(src.read_bytes().splitlines())
        if args.dump:
            (args.dump / version).write_bytes((unit / "patchelf").read_bytes())
            (args.dump / version).chmod(0o755)
        if version == "notation":
            checked = src.read_text().replace("/-- An informational option", """private theorem operand_eq {α} (rest : List Word) (step : Word → List Word → CLI α) :
    (operand rest in step : CLI α) = (rest.casesOn missingArg step : CLI α) := rfl

/-- An informational option""")
            src.write_text(checked)
            subprocess.run([compile_lean[1], "-DwarningAsError=true", "Main.lean", "-o",
                            "Main.olean", "--setup", str(build / "ir/Main.setup.json")],
                           cwd=unit, env=env, check=True)
    rejected = Path(workspace) / "abbrev"
    rejected.mkdir()
    higher_order = baseline.decode().replace("/-- An informational option", """private abbrev operand (args : List Word) := @List.casesOn Word (fun _ => CLI (Option Command)) args missingArg

/-- An informational option""").replace("args.casesOn missingArg fun", "operand args fun")
    (rejected / "Main.lean").write_text(higher_order)
    attempt = subprocess.run([compile_lean[1], "Main.lean", "--setup", str(build / "ir/Main.setup.json")],
                             cwd=rejected, env=env, capture_output=True, text=True)
    assert attempt.returncode and "failed to infer structural recursion" in attempt.stdout
    out["partial_abbrev"] = "fails structural recursion"
out["selected_matches"] = out["baseline"]["patchelf"] == describe(build / "bin/patchelf")
assert out["selected_matches"]
print(json.dumps(out, indent=2))
