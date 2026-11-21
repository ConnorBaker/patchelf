#!/usr/bin/env python3
"""Fresh bounded c326 source reverse; no native build or target-success qualifier."""
import argparse, gzip, hashlib, json, os, pathlib, shutil, subprocess, tempfile
ap=argparse.ArgumentParser();ap.add_argument("--lower",type=pathlib.Path,required=True);ap.add_argument("--sdk",type=pathlib.Path,required=True);ap.add_argument("--repo",type=pathlib.Path,required=True);a=ap.parse_args()
packet=pathlib.Path(__file__).resolve().parent
manifest=json.load(gzip.open(packet/"bindings.json.gz"));nodes=manifest["nodes"];refs=json.loads((packet/"source-refs.json").read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix="mips-primary-replay-") as temp:
 t=pathlib.Path(temp);(t/"lib").mkdir();env={**os.environ,"LEAN_PATH":str(t)+":"+str(t/"lib"),"PATH":str(a.sdk)+":"+os.environ["PATH"]}
 def run(cmd):
  r=subprocess.run([str(x) for x in cmd],cwd=t,env=env,text=True,capture_output=True)
  assert r.returncode==0,(cmd,r.returncode,r.stdout,r.stderr)
  assert "sorryAx" not in r.stdout,(cmd,r.stdout)
  return r.stdout
 for n,v in nodes.items():
  if v["path"].startswith("lib/"):
   src=a.lower/pathlib.Path(v["path"]).relative_to("lib");out=t/v["path"];out.parent.mkdir(parents=True,exist_ok=True)
   assert sha(src)==v["source"],src;shutil.copyfile(src,out)
   for suffix,digest in v["artifacts"].items():
    old=src.with_suffix(suffix);new=out.with_suffix(suffix);assert sha(old)==digest,old;shutil.copyfile(old,new)
  else:
   out=t/(n+".lean")
   if n in refs:
    q=refs[n];out.write_bytes(subprocess.check_output(["git","show",q["commit"]+":"+q["path"]],cwd=a.repo))
   else:shutil.copyfile(packet/"source"/(n+".lean"),out)
   assert sha(out)==v["source"],n
 seen=set()
 def build(n):
  if n in seen:return
  for dep in nodes[n]["deps"]:build(dep)
  v=nodes[n]
  if not v["path"].startswith("lib/"):
   run([a.sdk/"lean","-o",n+".olean",n+".lean"])
   assert sha(t/(n+".olean"))==v["artifacts"][".olean"],n
  seen.add(n)
 for n in nodes:build(n)
 for n,v in nodes.items():
  src=t/v["path"] if v["path"].startswith("lib/") else t/(n+".lean")
  actual={}
  for line in run([a.sdk/"lean","--deps",src]).splitlines():
   dep=pathlib.Path(line).resolve()
   if not dep.is_relative_to(t):continue
   name=str(dep.relative_to(t)).removeprefix("lib/").removesuffix(".olean").replace("/",".")
   actual[name]=sha(dep)
  assert actual==v["deps"],(n,actual,v["deps"])
 for root in ["VerifiedPrimary","EndToEnd"]:run([a.sdk/"leanchecker",root])
 # Genuine originals and aliases are the unchanged parent receipt fixtures.
 parent=packet.parent
 with gzip.open(parent/"cpp-cache.gz","rb") as f:base=f.read()
 (t/"cpp-cache").write_bytes(base)
 edits=json.loads((packet/"fixtures.json").read_text())
 for name,q in edits.items():
  b=bytearray(base)
  for offset,value in q["edits"]:b[offset]=value
  (t/name).write_bytes(b);assert sha(t/name)==q["sha256"],name
 shutil.copyfile(packet/"source"/"Controls.lean",t/"Controls.lean")
 stdout=run([a.sdk/"lean","Controls.lean"])
 assert stdout==(packet/"Controls.log").read_text(),stdout
 print(json.dumps({"status":"PASS","product":manifest["product"],**manifest["totals"],"kernels":2,"controls":10}))
