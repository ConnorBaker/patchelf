#!/usr/bin/env python3
"""Strict component replay against explicitly supplied, source-bound product imports."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess
ap=argparse.ArgumentParser()
for flag in ["lean","repo","product","out"]:ap.add_argument("--"+flag,required=True)
ap.add_argument("--case",nargs=6,action="append",default=[],metavar=("SOURCE","REQUEST","POS","OLDLEN","HASH32","EXPECTED"))
a=ap.parse_args();here=pathlib.Path(__file__).resolve().parent;out=pathlib.Path(a.out).resolve();out.mkdir(parents=True,exist_ok=False)
product=pathlib.Path(a.product).resolve(); frozen=json.loads((here/"source-freeze.json").read_text());bound={r["module"]:r for r in frozen}
for h in json.loads((here/"helper-origins.json").read_text()):
 b=subprocess.check_output(["git","-C",a.repo,"show",h["revision"]+":"+h["path"]]);assert hashlib.sha256(b).hexdigest()==bound[h["module"]]["source_sha256"]
 (out/(h["module"]+".lean")).write_bytes(b)
for name in ["ReferenceCover.lean","Probe.lean","Controls.lean"]:shutil.copyfile(here/name,out/name)
# Every production source in this root's transitive project cone must match.
for m in json.loads((here/"cone.json").read_text())["modules"]:
 if m["module"].startswith("Patchelf."):
  rel=pathlib.Path(*m["module"].split(".")).with_suffix(".lean")
  assert hashlib.sha256((product/rel).read_bytes()).hexdigest()==m["sha256"], str(rel)
env={k:os.environ[k] for k in ["PATH","LC_ALL"] if k in os.environ};env["LEAN_PATH"]=str(out)+os.pathsep+str(product/".lake/build/lib/lean")
records=[]
def run(args):
 r=subprocess.run([a.lean,"-j1","-DwarningAsError=true"]+args,cwd=out,env=env,text=True,capture_output=True)
 records.append(dict(args=args,exit=r.returncode,stdout=r.stdout,stderr=r.stderr));(out/"replay.json").write_text(json.dumps(records,indent=2)+"\n")
 if r.returncode:raise SystemExit(r.stdout+r.stderr)
for m in ["NoteMemoryView","ProjectedSpellingPool","LiveNameInfix","ReferenceCover"]:run(["-o",m+".olean",m+".lean"])
run(["--run","Controls.lean"])
for case in a.case:run(["--run","Probe.lean"]+case)
print(json.dumps(records[-1],indent=2))
