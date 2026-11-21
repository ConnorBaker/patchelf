"""Compare the identical reached public caller on four proofs of successful checks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import tempfile

here = Path(__file__).resolve().parent
old = "fa409b23f87d72fa84407607dc2f4452e7ff8aba085a3bfca53699a0a2c21c8a"
direct = "a901bb8fa538d9cca98ab6746c2aa6df3c54f1e14773f18f63293a18328950d6"
roots = ["PublicationProjection", "OrdinaryPublication", "FittedFile"]
declarations = ["visible_of_plain", "occurrence_of_check", "projections", "publish",
                "restoreOfOriginal", "flagFileOfMode"]
def sha(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def patch(work, name, reverse=False):
    command = ["patch", "-s", "--fuzz=0", "-p1", "-i", here / (name + ".patch")]
    sp.run(command + (["-R"] if reverse else ["--forward"]), cwd=work, check=True)

def experiment(name, dest, args, parents):
    work = dest / name
    work.mkdir()
    for n in roots:
        shutil.copy(args.publisher / (n + ".lean"), work)
    mod = work / "PublicationProjection.lean"
    assert sha(mod) in (old, direct)
    if sha(mod) == direct and name == "before":
        patch(work, "direct", True)
    if sha(mod) == old and name != "before":
        patch(work, "direct")
    if name not in ("before", "direct"):
        patch(work, name)
    env = dict(os.environ, LEAN_PATH=f"{work}:{args.prefix}", PATH=f"{args.sdk}:{os.environ['PATH']}")
    def lean(*a):
        return sp.check_output([args.sdk / "lean", *a], cwd=work, env=env, text=True)
    records = {}
    for n in roots:
        p = work / (n + ".lean")
        lean("-DwarningAsError=true", "-o", p.with_suffix(".olean"), p)
        deps = [Path(x) for x in lean("--deps", p).splitlines()]
        local = {}
        for dep in deps:
            for root in (work,args.prefix):
                if dep.is_relative_to(root):
                    other = ".".join(dep.relative_to(root).with_suffix("").parts)
                    local[other] = sha(dep)
                    expected = records[other]["olean"] if root == work else parents[other]["facets"][".olean"]
                    assert expected == local[other]
        records[n] = {"source": sha(p), "physical":len(p.read_bytes().splitlines()),
                      "olean":sha(p.with_suffix(".olean")), "direct": local}
        sp.run([args.sdk / "leanchecker", n], cwd=work, env=env, check=True)
    source = work / "Audit.lean"
    source.write_text("import FittedFile\n" + "".join(
        f"#print axioms PackageRpath.Publication.{n}\n" for n in declarations))
    axioms = lean("-DwarningAsError=true", source).splitlines()
    assert len(axioms) == len(declarations) and all("sorryAx" not in line for line in axioms)
    source.write_text("""import FittedFile
import Lean
open Lean Elab Command
run_elab do
  let env ← getEnv
  let mut count := 0
  for nm in [`PublicationProjection,`OrdinaryPublication,`FittedFile] do
    let some idx := env.getModuleIdx? nm | throwError "missing module"
    for (decl, _) in env.constants.toList do
      if env.getModuleIdxFor? decl == some idx then
        let ax ← Lean.collectAxioms decl
        unless ax.all (fun n => [``propext,``Quot.sound,``Classical.choice].contains n) do
          throwError "unsupported axiom at {decl}: {ax}"
        count := count + 1
  logInfo m!"{count}"
""")
    owned = int(lean("-DwarningAsError=true",source).strip())
    source.write_text("""import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{ module := `FittedFile }] {}
  IO.println (String.intercalate "\\n" (e.header.moduleNames.toList.map toString))
""")
    modules = set(lean("--run", source).splitlines())
    project = set(parents) & modules
    assert set(roots) <= modules
    for n in project:
        p = args.prefix / Path(*n.split(".")).with_suffix(".lean")
        record = parents[n]
        assert sha(p) == record["source"]
        for suffix, value in record["facets"].items():
            assert sha(p.with_suffix(suffix)) == value
        assert set(record["direct"]) <= project
        assert all(parents[d]["facets"][".olean"] == h for d,h in record["direct"].items())
    return {"owned_declarations":owned, "project_modules":len(project)+len(records),
            "project_physical":sum(parents[n]["physical"] for n in project)+sum(x["physical"] for x in records.values()),
            "project_edges":sum(len(parents[n]["direct"]) for n in project)+sum(len(x["direct"]) for x in records.values()),
            "project_closure":sorted(project | set(roots)), "published":records, "axioms":axioms,
            "compiler_environment":len(modules), "sdk_modules": sorted(modules-project-set(roots))}

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("sdk","prefix","bindings"):
        ap.add_argument(key,type=Path)
    ap.add_argument("--publisher", type=Path, default=here.parent/"publication")
    ap.add_argument("--report", type=Path)
    ap.add_argument("--rc", type=Path)
    args = ap.parse_args()
    for key in ("sdk","prefix","bindings","publisher"):
        setattr(args,key,getattr(args,key).resolve())
    parents = json.loads(args.bindings.read_text())
    with tempfile.TemporaryDirectory(prefix="projection-comparison-") as tmp, ThreadPoolExecutor(4) as pool:
        names = ["before", "direct", "attach", "wpbind"]
        results = dict(zip(names,pool.map(lambda n: experiment(n,Path(tmp),args,parents),names)))
    pin_probe = sp.run([args.sdk/"lean","-DwarningAsError=true",here/"ReleaseCandidate.lean"],
                       capture_output=True,text=True)
    assert pin_probe.returncode and "MonadAttach (Except ε)" in pin_probe.stdout + pin_probe.stderr
    if args.rc:
        sp.run([args.rc/"lean","-DwarningAsError=true",here/"ReleaseCandidate.lean"],check=True)
    assert all(rec["project_closure"] == results["before"]["project_closure"] for rec in results.values())
    for n in names:
        rec = results[n]
        print(n,rec["project_modules"],rec["project_physical"],rec["project_edges"],rec["compiler_environment"])
    if args.report:
        args.report.write_bytes(gzip.compress(json.dumps(results,sort_keys=True).encode(), mtime=0))
