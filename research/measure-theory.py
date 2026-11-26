"""Measure the selected editor using Lake's transitive import manifest."""
import json
from pathlib import Path
import subprocess
import sys


def tally(paths):
    contents = [path.read_bytes() for path in paths]
    return {"files": len(contents), "lines": sum(len(data.splitlines()) for data in contents),
            "bytes": sum(map(len, contents))}


def measure(root):
    theory = root / "theory"
    editor = root / "editor"
    subprocess.run(["lake", "build", "patchelf-theory"], cwd=theory, stdout=sys.stderr, check=True)
    setup = json.loads((theory / ".lake/build/ir/ReplacementCmd.setup.json").read_text())
    projects = {"Editor": editor, "ElfTheory": theory}
    command = {theory / "ReplacementCmd.lean"}
    for name in setup["importArts"]:
        package = name.partition(".")[0]
        if package in projects:
            command.add(projects[package].joinpath(*name.split(".")).with_suffix(".lean"))
    local = {p for p in command if p.is_relative_to(theory)}
    shared = command - local
    all_local = set(theory.glob("*.lean")) | set((theory / "ElfTheory").rglob("*.lean"))
    adapter = {editor / "Editor/output.cpp"}
    broad = {editor / "Main.lean"} | set((editor / "Editor").rglob("*.lean"))
    proofs = {p for p in (editor / "proofs").glob("*.lean") if p.name != "lakefile.lean"}
    replays = {p for p in (theory / "tests").iterdir() if p.suffix in {".py", ".lean"}}
    groups = {"local": local, "shared": shared, "all_local": all_local, "reachable": command | adapter,
              "maintained": all_local | shared | adapter, "replays": replays,
              "both_products_and_proofs": all_local | broad | proofs | adapter}
    return {name: tally(paths) for name, paths in groups.items()}


if __name__ == "__main__":
    print(json.dumps(measure(Path(__file__).resolve().parents[1]), indent=2))
