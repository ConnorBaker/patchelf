"""Interpret the same pair of freshly edited clients under fixed competing provider contexts."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
joint = runpy.run_path(str(HERE.parent / "package/check.py"))
package = joint["package"]
moved, installed, compare = (package[k] for k in ("moved", "installed_zlib", "compare"))
roles = runpy.run_path(str(HERE.parent / "roles/build.py"))
n = compare.n
version = "ZLIB_1.2.9"
symbol = "uncompress2"
soname = installed.SONAME
base = "450f926d2"


def provider(file, env, libs):
    sample = moved.run(file, env=env | {"LD_DEBUG": "bindings"})
    line, = [s for s in sample.stderr.decode().splitlines()
             if f"binding file {file} [" in s and re.search(r"symbol .uncompress2' \[ZLIB_1\.2\.9\]", s)]
    resolved = Path(re.search(r" to (.+?) \[", line)[1])
    role, = [k for k, v in libs.items() if resolved.samefile(v)]
    return role, sample.stdout.decode().strip()


def check(work, native):
    moved.build(work)
    installed.installed(work, {"lean": moved.LEAN, "upstream": work / "upstream"},
                        moved.OLD, moved.REQUESTED, moved.live, moved.write)
    root = work / "installed"
    (root / "bin").mkdir()
    original = work / "zlib-first"
    outputs = [root / "bin" / label for label in ("runpath", "rpath")]
    for flags, out in zip(([], ["--force-rpath"]), outputs):
        moved.run(native, *flags, "--set-rpath", moved.REQUESTED, "--output", out, original)
        out.chmod(0o755)
    pin = json.loads((HERE.parent / "roles/result.json").read_text())
    assert moved.sha(native) == pin["native"]["sha256"]
    for output in outputs:
        expected = pin["package"]["candidate-" + output.name]
        assert moved.sha(original) == expected["source"] and moved.sha(output) == expected["file"]
    libs = {dir: root / dir / soname for dir in ("old", "lib")}
    libc = Path("/lib/aarch64-linux-gnu/libc.so.6")
    interp = Path(re.search(r"Requesting program interpreter: ([^\]]+)", compare.metadata.read(original, "-l"))[1])
    files = libs | {"system": libc, "interpreter": interp}
    objects = {key: compare.metadata.provider(file) for key, file in files.items()}
    for obj in objects.values():
        obj["definitions"] = [row for row in obj["definitions"] if row[:2] == [symbol, version]]
    needed = compare.metadata.headers(original)["NEEDED"]
    assert needed == [soname, libc.name, interp.name], needed
    paths = [(moved.REQUESTED, root / "lib"), ("environment", root / "old"), ("system", libc.parent)]
    items = []
    for text, directory in paths:
        for name in needed:
            possible = directory / name
            for index, file in enumerate(files.values()):
                if possible.is_file() and possible.samefile(file):
                    items.append(f"(({n(text)},{n(name)}),{index})")
    slots = re.findall(r"^(\w+)\s+\w+ R_AARCH64_JUMP_SLOT\s+\w+ uncompress2@ZLIB_1.2.9\s", compare.metadata.read(original, "-r"), re.M)
    slot, = [int(s, 16) for s in slots]
    env, closure = compare.compile_reader(work)
    assert (work / "ElfInput.lean").read_bytes() == subprocess.check_output(
        ["git", "show", f"{base}:research/denotation/package-binding/ElfInput.lean"], cwd=compare.native.REPO)
    subprocess.run(["patch", "-s", "-p1", "-i", HERE / "reader.patch"], cwd=work, check=True)
    shutil.copyfile(HERE / "Direct.lean", work / "Direct.lean")
    for module in ["ElfInput", "Direct"]:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                       cwd=work, env=env, check=True, stdout=sys.stderr)
    if mathlib_root := os.environ.get("PATCHELF_MATHLIB"):
        mathlib = Path(mathlib_root).resolve()
        assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=mathlib, text=True).strip() == (
            "25af27fb7047bced697eba2c9c7932584be12c21")
        libraries = [mathlib / ".lake/build/lib/lean", *sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))]
        math_env = env | {"LEAN_PATH": os.pathsep.join([*map(str, libraries), str(work)])}
        shutil.copyfile(HERE / "Factor.lean", work / "Factor.lean")
        subprocess.run(["lean", "-DwarningAsError=true", "-o", "Factor.olean", "Factor.lean"],
                       cwd=work, env=math_env, check=True)
        subprocess.run(["leanchecker", "--fresh", "Factor"], cwd=work, env=math_env, check=True)
    script = ["import Direct", "open PackageBinding", *compare.facts(objects), compare.WORLD,
              "def files := " + compare.lean_list(items),
              "def main (args : List String) : IO Unit := do",
              '  let [input, r, t] := args | throw (IO.userError "files")',
              f"  let read := fun (file : System.FilePath) => do IO.ofExcept (ElfInput.directSlots (← IO.FS.readBinFile file) [{slot}])",
              "  let original ← read input", "  let rp ← read r", "  let lp ← read t",
              "  unless !original.1 && original.2.runpath.isEmpty && !rp.1 && lp.1 && rp.2 == lp.2 &&",
              f'    rp.2 == setRunpath [{n(moved.REQUESTED)}] original.2 do throw (IO.userError "role, imports or paths")']
    results = []
    for context, environment, resident in [("clean", [], False), ("competing", ["environment"], False),
                                            ("already_loaded", ["environment"], True)]:
        preload = {"LD_PRELOAD": str(libs["old"])} if resident else {}
        runtime = moved.FIXED | ({"LD_LIBRARY_PATH": str(root / "old")} if environment else {})
        runtime |= preload
        aliases = [f"⟨3,[{n(interp.name)}]⟩"]
        if resident:
            aliases.append(f"⟨0,[{n(soname)}]⟩")
        prior = compare.lean_list(aliases)
        dirs = compare.lean_list(map(n, environment))
        scope = '["old"]' if resident else "[]"
        for output, var in zip(outputs, ["rp", "lp"]):
            elected, stdout = provider(output, runtime, libs)
            definition, = objects[elected]["definitions"]
            script += [f'  let w := {{world files {prior} {scope} with after := [{n("system")} ]}}',
                       f'  let b ← IO.ofExcept ((directBinding w {dirs} {var}).mapError fun _ => "failed binding")',
                       '  IO.println (b.map fun x => (x.named,x.defining,x.value))']
            results.append({"context": context, "tag": output.name, "provider": elected,
                            "versioned_value": definition[2], "process": stdout})
    (work / "Compare.lean").write_text("\n".join(script) + "\n")
    agreed = subprocess.run(["lean", "-DwarningAsError=true", "--run", "Compare.lean", original, *outputs],
                            cwd=work, env=env, text=True, stdout=subprocess.PIPE)
    if agreed.returncode:
        raise RuntimeError(agreed.stdout)
    results_lean = agreed.stdout.splitlines()
    for measured, lean in zip(results, results_lean, strict=True):
        role, val = measured["provider"], measured["versioned_value"]
        assert lean == f"[({role}, ({role}, {val}))]", (measured, lean)
    assert [r["provider"] for r in results] == ["lib", "lib", "old", "lib", "old", "old"]
    subprocess.run(["leanchecker", "--fresh", "Direct"], cwd=work, env=env, check=True)
    modules = [n for n in closure if not n.startswith("Batteries.")] + ["Direct"]
    owned = sum(len((work / (n.replace(".", "/") + ".lean")).read_bytes().splitlines()) for n in modules)
    return {"native": moved.sha(native), "source": moved.sha(original), "slot": slot,
            "project_lean_with_imports": owned, "direct_lean": len((HERE / "Direct.lean").read_bytes().splitlines()),
            "outputs": {f.name: moved.sha(f) for f in outputs}, "providers": {k: moved.sha(v) for k,v in libs.items()},
            "reader": moved.sha(work / "ElfInput.lean"), "cases": results}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-role-meaning-") as tmp:
        work = Path(tmp)
        build = work / "build"
        build.mkdir()
        native = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else roles["build"](build)
        print(json.dumps(check(work, native), indent=2))
