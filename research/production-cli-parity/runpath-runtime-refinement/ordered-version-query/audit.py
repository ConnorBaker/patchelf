"""Inspect compiler import closures and axioms after verify.py has built the selected package."""
import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
for n in ("sdk", "imports", "sources", "project", "out"):
    p.add_argument("--" + n, required=True, type=Path)
a = p.parse_args()
packet, source, libs = Path(__file__).resolve().parent, a.sources.resolve(), a.imports.resolve()
sdk = a.sdk.resolve()
lean = sdk / "bin/lean"
env = {**os.environ, "LEAN_PATH": str(libs)}
research = json.loads((packet / "sources.json").read_text())
production = json.loads((packet / "production.json").read_text())["selected"]
files = {n: source / (n + ".lean") for n in research}
files.update({n: a.project.resolve() / Path(*n.split(".")).with_suffix(".lean") for n in production})
for n, f in files.items():
    expected = research[n]["sha256"] if n in research else production[n]["source"]
    assert hashlib.sha256(f.read_bytes()).hexdigest() == expected, n
graph, arts = {}, {}
for n, f in files.items():
    deps = subprocess.check_output([lean, "--deps", f], env=env, text=True)
    graph[n] = []
    for row in deps.splitlines():
        path = Path(row).resolve()
        if path.is_relative_to(libs):
            name = ".".join(path.relative_to(libs).with_suffix("").parts)
            assert name in files, name
            graph[n].append(name)
        elif not path.is_relative_to(sdk):
            raise RuntimeError(f"untracked dependency {path}")
    artifact = libs / Path(*n.split(".")).with_suffix(".olean")
    arts[n] = hashlib.sha256(artifact.read_bytes()).hexdigest()

def cone(n):
    return {n}.union(*(cone(m) for m in graph[n]))

def cost(mods):
    rows = [files[n].read_bytes().splitlines() for n in mods]
    return {"modules":len(rows), "physical":sum(map(len,rows)),
            "nonblank":sum(bool(l.strip()) for ls in rows for l in ls)}

owned = {}
for group in ([n for n in research if n != "RoleWitness"], ["RoleWitness"]):
    audit = libs / ("Audit" + group[-1] + ".lean")
    code = "import Lean\n" + "".join("import " + n + "\n" for n in group)
    code += """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in [MODULES] do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for (n,_) in env.constants.toList do
      if env.getModuleIdxFor? n == some idx then
        logInfo m!"OWNED {mod} {n}"
        elabCommand (← `(#print axioms $(mkIdent n)))
""".replace("MODULES", ",".join("`"+n for n in group))
    audit.write_text(code)
    text = subprocess.check_output([lean, "-DwarningAsError=true", "-DmaxHeartbeats=200000", audit],
                                   env=env, text=True)
    decls = re.findall(r"^OWNED (\w+) ", text, flags=re.M)
    assert set(decls) == set(group)
    for ax in re.findall(r"depends on axioms:\s*\[([^\]]+)\]", text):
        assert set(re.split(r",\s*", ax.strip())) <= {"propext","Classical.choice","Quot.sound"}, ax
    owned.update({n:decls.count(n) for n in group})
report = {"owned":owned, "direct":graph, "artifacts":arts,
          "transitive_bindings":sum(len(cone(n))-1 for n in files),
          "cost":{n:cost(cone(n)) for n in ("PublicWinners","QueryMain","CheckedWinners","GNUOrder",
                                              "SysVOrder","RoleWitness","RouteFields")},
          "production":cost(production), "all_research":cost(research), "union":cost(files),
          "per_research":{n:cost([n]) for n in research}}
a.out.write_text(json.dumps(report,indent=2)+"\n")
