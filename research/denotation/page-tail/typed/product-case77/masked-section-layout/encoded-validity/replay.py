"""Authenticate the exact imported materials and check this extension on a supplied 3e VM prefix."""
import argparse
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "from-original"
OLD = json.loads(gzip.decompress((BASE / "bindings.json.gz").read_bytes()))
OWNED = ("PoolValidity", "LayoutValidity", "OriginalFamily", "FamilyInput", "Scope")
FIXTURES = HERE.parent.parents[2] / "activated/source-contract/originals.json.gz"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def replay(sdk, tiers, record):
    with tempfile.TemporaryDirectory(prefix="patchelf-typed-family-") as tmp:
        top = Path(tmp)
        env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"], "LEAN_PATH": os.pathsep.join(map(str, [top, *tiers]))}
        def run(tool, *args, cwd=top):
            return subprocess.check_output([sdk/tool, *args], cwd=cwd, env=env, text=True)
        mods = {}
        def visit(name):
            if name in mods:
                return
            suffix = Path(*name.split(".")).with_suffix(".lean")
            roots = [top] if name in OWNED else tiers
            if name in OWNED:
                shutil.copyfile(HERE/suffix,top/suffix)
            path = next(root/suffix for root in roots if (root/suffix).is_file())
            cwd = next(root for root in roots if root/suffix == path)
            deps = []
            for entry in run("lean", "--deps", suffix, cwd=cwd).splitlines():
                p = Path(entry)
                if p.is_relative_to(sdk.parent):
                    continue
                r = next(r for r in [top, *tiers] if p.is_relative_to(r))
                dep = ".".join(p.relative_to(r).with_suffix("").parts)
                visit(dep)
                assert digest(p) == mods[dep]["facets"][".olean"], (name,dep)
                deps.append(dep)
            if name in OWNED:
                run("lean", "-DwarningAsError=true", "-o",suffix.with_suffix(".olean"),suffix)
                facets = {".olean":digest(path.with_suffix(".olean"))}
            else:
                facets = {x:digest(path.with_suffix(x)) for x in OLD[name]["facets"]}
                assert facets==OLD[name]["facets"] and deps==OLD[name]["direct"] and digest(path)==OLD[name]["sourceSHA"],name
            mods[name] = {"sourceSHA":digest(path),"physical":len(path.read_bytes().splitlines()),"facets":facets,"direct":deps}
        for n in OWNED:
            visit(n)
        run("leanchecker", *OWNED)
        audit = top/"AuditThis.lean"
        names = ",".join('`'+m for m in OWNED)
        audit.write_text("""import Lean
import Scope
open Lean
run_elab do
  let env ← getEnv
  let mut count := 0
  let mut proofs := 0
  for (name,decl) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    if [""" + names + """].contains env.header.moduleNames[index.toNat]! then
      let axioms ← collectAxioms name
      if decl.isUnsafe || axioms.any (fun ax => ![`propext,`Classical.choice,`Quot.sound].contains ax) then
        throwError "unexpected declaration {name} {axioms}"
      count := count+1
      if decl matches .thmInfo _ then proofs := proofs+1
  logInfo m!"owned {count}, theorems {proofs}, standard axioms"
""")
        result = {"audit":run("lean","-DwarningAsError=true",audit).strip(),"controls":{}}
        for name,encoded in json.loads(gzip.decompress(FIXTURES.read_bytes())).items():
            path = top/(name+".src")
            path.write_bytes(base64.b64decode(encoded))
            result["controls"][name] = {"inputSHA256":digest(path),"rows":run("lean","-DwarningAsError=true","--run","Scope.lean",path).splitlines()}
        def closure(roots):
            d=OLD|mods
            seen=set()
            def add(n):
                if n in seen: return
                seen.add(n)
                for x in d[n]["direct"]: add(x)
            for root in roots: add(root)
            return {"modules":len(seen),"lines":sum(d[n]["physical"] for n in seen),"edges":sum(len(set(d[n]["direct"])) for n in seen),"bindingOccurrences":sum(len(d[n]["direct"]) for n in seen)}
        result["cost"] = {k:closure(rs) for k,rs in {"placed tree premise":["LayoutInputs"],"placed family":["FamilyInput"],
            "pool replacement":["PoolValidity"],"controls":["Scope"],"unchanged caller":["TypedWinner"],
            "caller and optional family":["TypedWinner","FamilyInput"]}.items()}
        own = {k:v for k,v in mods.items() if k in OWNED}
        result["fromOriginalBindingsSHA256"]=digest(BASE/"bindings.json.gz")
        if record:
            for path,d in [(HERE/"bindings.json",own),(HERE/"results.json",result)]:
                path.write_text(json.dumps(d,indent=2,sort_keys=True)+"\n")
        else:
            assert own==json.loads((HERE/"bindings.json").read_text())
            expected=json.loads((HERE/"results.json").read_text())
            assert result==expected
        print(json.dumps(result["cost"],indent=2),result["audit"])

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path)
    p.add_argument("tiers",type=Path,nargs="+")
    p.add_argument("--record",action="store_true")
    a=p.parse_args()
    replay(a.sdk.resolve(),[x.resolve() for x in a.tiers],a.record)
