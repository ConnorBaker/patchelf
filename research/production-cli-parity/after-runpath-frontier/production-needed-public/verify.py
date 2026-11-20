"""Check the full normal replacement command against one consistent production build."""
import argparse
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for option in ("lean", "repository", "production", "output"):
    parser.add_argument("--" + option, type=Path, required=True)
parser.add_argument('--revision', default='1fc174237ddfb3333e5d37b916af3cd522b6434b')
parser.add_argument('--catalogue', type=Path, default=Path(__file__).resolve().with_name('source-pins.json'))
args = parser.parse_args()
lean, repo, product, work = (p.resolve() for p in (args.lean,args.repository,args.production,args.output))
here = args.catalogue.resolve().parent
ref = args.revision
pins = json.loads(args.catalogue.read_text())
work.mkdir(parents=True, exist_ok=False)
sources, imports = work / "sources", work / "imports"
sources.mkdir()
imports.mkdir()

def git(repo, *argv):
    return subprocess.check_output(["git", "-C", repo, *argv])

def digest(data):
    return hashlib.sha256(data).hexdigest()

if git(product, "diff", ref, "--", "lean").strip():
    raise SystemExit("Production Lean sources differ from selected revision")
version = subprocess.check_output([lean, "--version"], text=True).strip()
if "f72c35" not in version:
    raise SystemExit("Use the pinned Lean 4.29.1 SDK")
library = product / "lean/.lake/build/lib/lean"
cli = product / "lean/.lake/packages/Cli/.lake/build/lib/lean"
if not (library / "Patchelf/Main.olean").is_file():
    raise SystemExit("Build the selected production executable with lake build first")
env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL")}
env["LEAN_PATH"] = os.pathsep.join(map(str, [imports, library, cli]))

def run(*argv):
    p = subprocess.run([lean, "-DwarningAsError=true", "-DmaxHeartbeats=200000", *argv],
                       cwd=sources, env=env, capture_output=True, text=True)
    if p.returncode or "warning:" in p.stdout + p.stderr:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout

results = {}
for name, pin in pins.items():
    if "revision" in pin:
        data = git(repo, "show", pin["revision"] + ":" + pin["path"])
    else:
        data = (here / pin["path"]).read_bytes()
    assert digest(data) == pin["sha256"], name
    path = sources / (name + ".lean")
    path.write_bytes(data)
    dependencies = {}
    for item in run("--deps", path.name).splitlines():
        lib = Path(item).resolve()
        roots = [("research", imports), ("production", library), ("Cli", cli), ("SDK", lean.parent.parent/"lib/lean")]
        label, base = next((lab, path) for lab,path in roots if lib.is_relative_to(path))
        dependencies[label + "/" + lib.relative_to(base).as_posix()] = digest(lib.read_bytes())
    artifact = imports / (name + ".olean")
    run("-o", str(artifact), path.name)
    results[name] = dict(source=pin["sha256"], artifact=digest(artifact.read_bytes()),
                         physical=len(data.splitlines()), nonblank=sum(bool(x.strip()) for x in data.splitlines()),
                         direct_imports=dependencies)

audit = sources / "Audit.lean"
modules = ", ".join("`" + name for name in results)
audit.write_text("import Lean\nimport " + next(reversed(results)) + "\nopen Lean Elab Command\nrun_cmd do\n"
                 "  let env ← getEnv\n  for name in [" + modules + "] do\n"
                 "    let some idx := env.getModuleIdx? name | throwError \"missing module\"\n"
                 "    for (decl, _) in env.constants.toList do\n"
                 "      if env.getModuleIdxFor? decl == some idx then\n"
                 "        logInfo m!\"OWNED {name} {decl}\"\n"
                 "        elabCommand (← `(#print axioms $(mkIdent decl)))\n")
log = run(audit.name)
for name in results:
    results[name]["owned"] = len(re.findall("^OWNED " + re.escape(name) + " ", log, re.M))
    assert results[name]["owned"], name
axioms = sorted({n.strip() for group in re.findall(r"depends on axioms: \[([^]]+)\]", log) for n in group.split(",")})
assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
(work / "receipt.json").write_text(json.dumps(dict(version=version, production=ref, research=results,
                                                 axioms=axioms), indent=2) + "\n")
print(work / "receipt.json")
