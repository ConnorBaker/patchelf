"""Time the exact selector, local choices, source license and emission separately on the recorded swaps."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for key in ("lean","imports","out"):
    p.add_argument("--"+key,type=Path,required=True)
p.add_argument("files",nargs="+",type=Path)
a=p.parse_args()
old=Path(__file__).resolve().parent.parent/"useful-stored-needed"
source=(old/"NeededUseful.lean").read_text()
# Use the actual private assign and the frozen implementation bodies in their own namespace.
# The instrumentation emits the bytes from these computations and checks the public result hash.
assert hashlib.sha256(source.encode()).hexdigest()=="e74051b33c0d6e104ea19600e425396f54226f558e7338853de7b2c2a4bffea5"
suffix="""
def measure (file dest : String) (left right : String) : IO Unit := do
  let src ← IO.FS.readBinFile file
  let opts := [(left.toUTF8,right.toUTF8),(right.toUTF8,left.toUTF8)]
  let start ← IO.monoNanosNow
  let ((f,ss),trace) ← IO.ofExcept ((shape src.size).run src)
  let selected ← IO.monoNanosNow
  let plan ← IO.ofExcept (assign src opts f ss)
  let words := writes ss plan.val
  let elected ← IO.monoNanosNow
  unless decide (Licensed src words trace) do throw (IO.userError "source license refused")
  let licensed ← IO.monoNanosNow
  let out := emit src words
  if out.size != src.size then throw (IO.userError "wrong output size")
  let emitted ← IO.monoNanosNow
  IO.FS.writeBinFile dest out
  IO.println (repr [selected-start,elected-selected,licensed-elected,emitted-licensed])
end Patchelf.Research.UsefulStoredNeeded
def main : List String → IO Unit
  | [file,dest,left,right] => Patchelf.Research.UsefulStoredNeeded.measure file dest left right
  | _ => throw (IO.userError "source dest left right")
"""
a.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(prefix="phase timing ",dir=a.out.resolve()))
probe=work/"Phase.lean"
probe.write_text(source.rsplit("end Patchelf.Research.UsefulStoredNeeded",1)[0]+suffix)
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"]=str(a.imports.resolve())
rows=[]
for i,path in enumerate(a.files):
    path=path.resolve()
    source_hash=hashlib.sha256(path.read_bytes()).hexdigest()
    item,=[r for r in json.loads((old/"profile.json").read_text()) if r["sha256"]==source_hash]
    left,right=item["swap"][:2]
    out=work/str(i)
    r=subprocess.run([str(a.lean.resolve()),"-DwarningAsError=true","-DmaxHeartbeats=200000","--run",str(probe),
                      str(path),str(out),left,right],cwd=work,env=env,capture_output=True,text=True,check=True)
    times=json.loads(r.stdout)
    assert len(times)==4 and not r.stderr
    assert hashlib.sha256(out.read_bytes()).hexdigest()==item["identical_output_sha256"]
    rows.append(dict(file=path.name,source_sha256=source_hash,output_sha256=item["identical_output_sha256"],
                     nanoseconds=dict(zip(("structural_reads","stored_election","source_license","emit"),times))))
report=work/"phases.json";report.write_text(json.dumps(rows,indent=2)+"\n");print(report)
