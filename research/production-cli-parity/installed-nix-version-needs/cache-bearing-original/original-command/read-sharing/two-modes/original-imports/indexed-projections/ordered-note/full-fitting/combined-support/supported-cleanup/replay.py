#!/usr/bin/env python3
import argparse,gzip,hashlib,json,os,pathlib,shutil,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument("--base",required=True,type=pathlib.Path);p.add_argument("--sdk",required=True,type=pathlib.Path);p.add_argument("--controls-lib",type=pathlib.Path);p.add_argument("--fixtures",type=pathlib.Path);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent
record=json.load(gzip.open(here/"closure.json.gz","rt"));receipt=json.loads((here/"verification.json").read_text())
new=["CleanupScan","CleanupEnroll","CleanupIdentity","CleanupPlanned"]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for m,r in record.items():
 if m not in new:
  assert sha(a.base/"src"/(m.replace(".","/")+".lean"))==r["source"],("source",m)
  assert sha(a.base/"lib"/(m.replace(".","/")+".olean"))==r["olean"],("facet",m)
 for n,h in r["direct"].items():assert record[n]["olean"]==h,("binding",m,n)
with tempfile.TemporaryDirectory(prefix="cleanup-replay-",dir="/dev/shm") as tmp:
 d=pathlib.Path(tmp);env=dict(os.environ,LEAN_PATH=f"{d}:{a.base/'lib'}",PATH=f"{a.sdk}:{os.environ.get('PATH','')}")
 for m in new:
  shutil.copyfile(here/"source"/(m+".lean"),d/(m+".lean"))
  assert sha(d/(m+".lean"))==record[m]["source"]
  subprocess.run([str(a.sdk/"lean"),"-DwarningAsError=true","-o",m+".olean",m+".lean"],cwd=d,env=env,check=True)
  assert sha(d/(m+".olean"))==record[m]["olean"],("fresh facet",m)
  subprocess.run([str(a.sdk/"leanchecker"),m],cwd=d,env=env,check=True)
 if a.fixtures or a.controls_lib:
  assert a.fixtures and a.controls_lib,"both optional control arguments required"
  for n,h in receipt["fixtureHashes"].items():assert sha(a.fixtures/n)==h,("fixture",n)
  shutil.copyfile(here/"source/CleanupCases.lean",d/"CleanupCases.lean")
  env["LEAN_PATH"]=f"{d}:{a.controls_lib}:{a.base/'lib'}"
  subprocess.run([str(a.sdk/"lean"),"--run","CleanupCases.lean",str(a.fixtures)],cwd=d,env=env,check=True)
print("strict source-bound cleanup replay PASS; temporary files removed")
