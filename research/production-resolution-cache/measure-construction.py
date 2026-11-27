"""Count project-owned source using the compiler's loaded modules for each construction."""
import json
from pathlib import Path
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def measure(scratch, env, entries=("ResidualPath", "DedicatedRealization", "DedicatedPath", "DedicatedPathSuccess")):
    theory, editor = ROOT/"theory", ROOT/"editor"
    locations = [theory, editor, HERE, ROOT/"research/compact-editor/bounded-spelling-roots",
                 ROOT/"research/denotation/tests"]
    tally = runpy.run_path(str(ROOT/"research/measure-theory.py"))["tally"]

    def sources(names):
        paths = set()
        for name in names:
            relative = Path(*name.split(".")).with_suffix(".lean")
            for directory in locations:
                if (directory/relative).is_file():
                    paths.add((directory/relative).resolve())
                    break
        return paths

    setup = json.loads((theory/".lake/build/ir/ReplacementCmd.setup.json").read_text())
    selected = sources(setup["importArts"]) | {p.resolve() for p in theory.glob("*.lean")}
    selected.update(p.resolve() for p in (theory/"ElfTheory").rglob("*.lean"))
    selected.add((editor/"Editor/output.cpp").resolve())
    result = {"selected_maintained": tally(selected)}
    probe = scratch/"LoadedConstruction.lean"
    for entry in entries:
        probe.write_text(f"import {entry}\nimport Lean\nrun_cmd do\n"
                         "  for n in (← Lean.getEnv).header.moduleNames do IO.println n\n")
        names = subprocess.check_output(["lean",probe],env=env,text=True).splitlines()
        construction = sources(names)
        assert (HERE/(entry+".lean")).resolve() in construction
        result[entry] = {"construction": tally(construction),
                         "with_selected_maintained": tally(construction | selected)}
    return result
