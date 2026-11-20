#!/usr/bin/env python3
"""Validate exact supplied parent bindings, rebuild the two join modules, replay cases."""
import argparse,hashlib,json,gzip,pathlib,os,subprocess,shutil
ap=argparse.ArgumentParser()
for k in ["lean","repo","product","fit-imports","raw-imports","out"]:ap.add_argument("--"+k,required=True)
ap.add_argument("--case",nargs=4,action="append",default=[],metavar=("SOURCE","REQUEST","OBSOLETE_HASH","EXPECTED"))
a=ap.parse_args();here=pathlib.Path(__file__).resolve().parent;out=pathlib.Path(a.out).resolve();out.mkdir(parents=True,exist_ok=False)
product=pathlib.Path(a.product).resolve();fit=pathlib.Path(a.fit_imports).resolve();raw=pathlib.Path(a.raw_imports).resolve();manifest=json.loads(gzip.decompress((here/"typed-parent.json.gz").read_bytes()))
def sha(b):return hashlib.sha256(b).hexdigest()
def show(rev,path):return subprocess.check_output(["git","-C",a.repo,"show",rev+":"+path])
for group,prefix,lib in [("project",product,product/".lake/build/lib/lean"),("upstreamCli",product/".lake/packages/Cli",product/".lake/packages/Cli/.lake/build/lib/lean")]:
 for name,r in manifest[group].items():
  rel=pathlib.Path(*name.split("."));assert sha((prefix/rel.with_suffix(".lean")).read_bytes())==r["source"],name
  assert sha((lib/rel.with_suffix(".olean")).read_bytes())==r["olean"],name
for name,r in manifest["research"].items():
 if name in ["Bridge","Factor","RewriteFrame","RewriteSpan"]:rev="0c03fd68";base="research/production-cli-parity/installed-nix-version-needs/new-spelling/version-slot/encode-pool-factor/"
 elif name == "RewriteRange":rev="09fbe89b";base="research/production-cli-parity/verdef-cleanup/"
 else:rev="09fbe89b";base="research/production-cli-parity/installed-nix-version-needs/new-spelling/typed-fitting/"
 assert sha(show(rev,base+name+".lean"))==r["source"],name
 assert sha((fit/(name+".olean")).read_bytes())==r["olean"],name
for r in json.loads((here/"raw-parent.json").read_text()):
 name=r["module"];assert sha((raw/(name+".lean")).read_bytes())==r["source_sha256"],name
 assert sha((raw/(name+".olean")).read_bytes())==r["artifact_sha256"],name
for f in ["TypedReference.lean","TypedWitness.lean","RunTyped.lean"]:shutil.copyfile(here/f,out/f)
env={k:os.environ[k] for k in ["PATH","LC_ALL"] if k in os.environ};env["LEAN_PATH"]=os.pathsep.join(map(str,[out,fit,raw,product/".lake/build/lib/lean",product/".lake/packages/Cli/.lake/build/lib/lean"]))
records=[]
def run(args):
 r=subprocess.run([a.lean,"-j1","-DwarningAsError=true"]+args,cwd=out,env=env,text=True,capture_output=True)
 records.append(dict(args=args,exit=r.returncode,stdout=r.stdout,stderr=r.stderr));(out/"replay.json").write_text(json.dumps(records,indent=2)+"\n")
 if r.returncode:raise SystemExit(r.stdout+r.stderr)
for m in ["TypedReference","TypedWitness"]:run(["-o",m+".olean",m+".lean"])
for case in a.case:run(["--run","RunTyped.lean"]+case)
print("exact parent bindings and two-module strict replay PASS; cases="+str(len(a.case)))
