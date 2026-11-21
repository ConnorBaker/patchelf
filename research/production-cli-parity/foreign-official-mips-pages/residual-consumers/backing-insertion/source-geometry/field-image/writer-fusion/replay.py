"""Warm replay on caller-supplied, hash-bound original/research compiler prefixes."""
import argparse, gzip, hashlib, json, os, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("--sdk",type=Path,required=True)
p.add_argument("--imports",required=True,help="Research prefix directories, colon-separated")
p.add_argument("--original-imports",required=True,help="Unmodified 678 prefix directories")
p.add_argument("--work",type=Path,required=True)
p.add_argument("--fixtures",type=Path,required=True,help="source-layout Fixtures output directory")
a=p.parse_args();here=Path(__file__).resolve().parent;work=a.work.resolve();work.mkdir(parents=True,exist_ok=True)
rows=json.loads(gzip.decompress((here/"bindings.json.gz").read_bytes()));receipt=json.loads((here/"receipt.json").read_text());own={f.stem:f for f in here.glob("*.lean")}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert sha(a.sdk/"lean")==receipt["sdkLeanSha256"],"SDK differs"
env=os.environ.copy();env["PATH"]=str(a.sdk.resolve())+":"+env["PATH"];env["LEAN_PATH"]=str(work)+":"+a.imports
prefixes=[Path(x) for x in a.imports.split(":")]
def artifact(n,ps):
 rel=Path(*n.split(".")).with_suffix(".olean")
 return next(p/rel for p in ps if (p/rel).is_file())
for n,r in json.loads((here/"original-bindings.json").read_text()).items():
 assert sha(artifact(n,[Path(x) for x in a.original_imports.split(":")]))==r["artifact"],n
for n,r in rows.items():
 if n not in own:assert sha(artifact(n,prefixes))==r["artifact"],n
for n,f in own.items():
 assert sha(f)==receipt["roots"][n],n
 (work/f.name).write_bytes(f.read_bytes())
def run(args,cwd=work,e=env):return subprocess.run(args,cwd=cwd,env=e,check=True,capture_output=True,text=True)
done=set()
def build(n):
 if n in done or n not in own:return
 for dep in rows[n]["imports"]:build(dep)
 run(["lean","-DwarningAsError=true","-o",n+".olean",n+".lean"]);done.add(n)
for n in ["OriginalEq","FinishedOriginal","Cases","Controls"]:
 if n=="Controls":run(["lean","-DwarningAsError=true","-o",n+".olean",n+".lean"])
 else:build(n)
for n in ["OriginalEq","FinishedOriginal"]:run(["leanchecker",n])
old=work/"original";old.mkdir(exist_ok=True);(old/"OldEntryBinding.lean").write_bytes(own["OldEntryBinding"].read_bytes());oe=env.copy();oe["LEAN_PATH"]=str(old)+":"+a.original_imports
run(["lean","-DwarningAsError=true","-o","OldEntryBinding.olean","OldEntryBinding.lean"],old,oe);run(["leanchecker","OldEntryBinding"],old,oe)
print(run(["lean","--run","Controls.lean"]).stdout,end="")
for c in json.loads((here/"cases.json").read_text()):
 names={"free":"free.elf","occupied":"occupied.elf","providerFree":"provider.elf.prepared","providerOccupied":"provider.elf.occupied"}
 src=a.fixtures/names[c["case"]];assert sha(src)==c["sourceSha256"];out=work/(c["case"]+".out")
 print(run(["lean","-DwarningAsError=true","--run","Cases.lean",str(src.resolve()),c["request"],str(out)]).stdout,end="")
 assert sha(out)==c["outputSha256"],c["case"]
print("Strict source replay, kernel checks, aliases and four whole outputs: PASS")
