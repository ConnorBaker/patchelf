"""Recover all historical research sources, then rebuild them against the exact combined lower."""
import argparse, concurrent.futures, gzip, hashlib, json, os, subprocess as sp, sys, tempfile
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for k in ["repo","sdk-bin","product"]:parser.add_argument("--"+k,type=Path,required=True)
a=parser.parse_args();repo=a.repo.resolve();sdk=a.sdk_bin.resolve();product=a.product.resolve();here=Path(__file__).resolve().parent
pub="research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command"
cache="research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326"
def read(ref,path):return sp.check_output(["git","-C",repo,"show",ref+":"+path])
def load(p):return json.load(gzip.open(p))
with tempfile.TemporaryDirectory(prefix="c92-public-rebind-")as t:
 d=Path(t);p=d/"public";c=d/"cache";p.mkdir();(c/"joined").mkdir(parents=True);(d/"historical").mkdir()
 (d/"historical/ledger.gz").write_bytes(gzip.compress(b"{}"))
 (p/"prior.gz").write_bytes(read("c2482cdb4",pub+"/on-eff95d105/bindings.json.gz"))
 (c/"prior.gz").write_bytes(read("c2482cdb4",pub+"/on-eff95d105/cache/bindings.json.gz"))
 (p/"original.elf").write_bytes(read("2b4b49d3","tests/no-rpath-prebuild/no-rpath-i386"))
 (p/"sources.py").write_bytes(read("2fdd9b70",pub+"/on-c326/sources.py"))
 sp.run([sys.executable,p/"sources.py",repo,p],check=True)
 source=json.loads(gzip.decompress(read("200d089c4",cache+"/sources.json.gz")))
 for k,r in load(c/"prior.gz").items():
  if k.startswith(("Patchelf.","Cli.")):continue
  s=source[k]
  if k=="FilePrefix":s=s.replace("  dsimp only\n","  dsimp only\n  simp only [foreign]\n")
  assert hashlib.sha256(s.encode()).hexdigest()==r["source"],k
  (c/"joined"/(k+".lean")).write_text(s)
 lower={k:r for k,r in load(here/"bindings.json.gz").items() if k.startswith(("Patchelf.","Cli."))}
 assert len(lower)==145
 (d/"lower.gz").write_bytes(gzip.compress(json.dumps(lower).encode()))
 env=dict(os.environ,PROOF_SDK=str(sdk))
 def run(name):
  sp.run([sys.executable,here/"transfer.py",d,product,name],env=env,check=True)
  assert load(d/name/"bindings.json.gz")==load((here if name=="public"else here/"cache")/"bindings.json.gz")
 with concurrent.futures.ThreadPoolExecutor(max_workers=2)as pool:list(pool.map(run,["public","cache"]))
