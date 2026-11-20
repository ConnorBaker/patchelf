#!/usr/bin/env python3
"""Replay the source-only object resource against an explicitly supplied coherent parent."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess
ap=argparse.ArgumentParser()
for flag in ["lean","repo","imports","out","input"]: ap.add_argument("--"+flag,required=True)
a=ap.parse_args(); here=pathlib.Path(__file__).resolve().parent; out=pathlib.Path(a.out).resolve()
out.mkdir(parents=True,exist_ok=False)
modules=["Certify","Dirty","ObjectSupport","ObjectPayloadSupport","ObjectJoin","ObjectPayloadCertify","ObjectResource"]
shared="research/production-cli-parity/runtime-path-stop/version-symbol-association/relocation-bindings/tls/"
for m in modules:
 data=(subprocess.check_output(["git","-C",a.repo,"show","f26f6603:"+shared+m+".lean"]) if m in ["Certify","Dirty"] else (here/(m+".lean")).read_bytes())
 (out/(m+".lean")).write_bytes(data)
for name in ["ObjectProbe.lean","AuditDirtyDomain.lean"]: shutil.copyfile(here/name,out/name)
env={k:os.environ[k] for k in ["PATH","LC_ALL"] if k in os.environ};env["LEAN_PATH"]=str(out)+os.pathsep+a.imports
records=[]
def run(args):
 p=subprocess.run([a.lean,"-j1","-DwarningAsError=true"]+args,cwd=out,env=env,text=True,capture_output=True)
 records.append(dict(args=args,exit=p.returncode,stdout=p.stdout,stderr=p.stderr))
 (out/"replay.json").write_text(json.dumps(records,indent=2)+"\n")
 if p.returncode: raise SystemExit(p.returncode)
for m in modules+["AuditDirtyDomain"]:run(["-o",m+".olean",m+".lean"])
run(["--run","ObjectProbe.lean",str(pathlib.Path(a.input).resolve())])
print(records[-1]["stdout"],end="")
