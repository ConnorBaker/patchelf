"""Compile the local sources a cache research replay actually imports."""
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCES = (HERE, ROOT/"theory", ROOT/"editor", ROOT/"research/compact-editor/bounded-spelling-roots",
           ROOT/"research/denotation/tests")
BATTERIES = ROOT/"editor/proofs/.lake/packages/batteries"


def environment(scratch):
    lib = BATTERIES/".lake/build/lib/lean"
    if not (lib/"Batteries/Data/List/Basic.olean").is_file():
        subprocess.run(["lake", "--dir", ROOT/"editor/proofs", "build", "Batteries.Data.List.Basic"], check=True)
    sdk = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (scratch, lib, sdk/"lib/lean"))),
                LEAN_SRC_PATH=os.pathsep.join(map(str, (*SOURCES, BATTERIES, sdk/"src/lean"))))


def build(scratch, env, entries):
    built = set()

    def compile_file(path):
        if path in built:
            return
        root = next(r for r in SOURCES if path.is_relative_to(r))
        deps = subprocess.check_output(["lean", "--src-deps", path], env=env, text=True).splitlines()
        for dep in map(Path, deps):
            if any(dep.is_relative_to(r) for r in SOURCES) and not dep.is_relative_to(BATTERIES):
                compile_file(dep)
        out = scratch/path.relative_to(root).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "--root="+str(root), "-o", out, path], env=env, check=True)
        built.add(path)

    for entry in entries:
        compile_file(entry.resolve())
    return built
