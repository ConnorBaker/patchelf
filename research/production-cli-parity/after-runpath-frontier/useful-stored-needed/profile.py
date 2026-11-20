"""Measure actual readers/commands and their elected byte footprints on unchanged installed sources."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for opt in ("lean","imports","out"):
    p.add_argument("--"+opt,type=Path,required=True)
p.add_argument("--timeout",type=float,default=20)
p.add_argument("files",nargs="+",type=Path)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=True)
work=Path(tempfile.mkdtemp(dir=a.out.resolve(),prefix="profile "))
root=Path(__file__).resolve().parent
helper=work/"Probe.lean"
helper.write_text("""import NeededUseful
open Patchelf.Elf.ClassView Patchelf.Research.StoredNeeded Patchelf.Research.UsefulStoredNeeded
def main : List String → IO Unit
  | ["old",path] => do
    let v ← IO.ofExcept (Patchelf.Research.StoredNeeded.observe (← IO.FS.readBinFile path))
    IO.println (repr (v.map fun (role,(r,s)) => (role,r.data.toList,s.data.toList)))
  | ["spans",path] => do
    let b ← IO.FS.readBinFile path
    let ((_,sites),ss) ← IO.ofExcept ((shape b.size).run b)
    IO.println (repr (ss.map fun s => (s.pos,s.len),sites.map fun s => s.word.len))
  | _ => throw (IO.userError "expected mode and source")
""")
sdk=[str(a.lean.resolve()),"-DwarningAsError=true","-DmaxHeartbeats=200000","--run"]
env={k:v for k,v in os.environ.items() if k in ("PATH","HOME","TMPDIR","LANG","LC_ALL")}
env["LEAN_PATH"]=str(a.imports.resolve())
def run(args):
    outfile=work/"usage"
    proc=subprocess.Popen(["/usr/bin/time","-o",outfile,"-f","%e %M",*sdk,*args],
                          cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,start_new_session=True)
    try:
        so,se=proc.communicate(timeout=a.timeout)
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid,signal.SIGKILL);proc.communicate()
        return {"timeout_seconds":a.timeout},None
    t,rss=outfile.read_text().splitlines()[-1].split()
    return {"exit":proc.returncode,"elapsed_s":float(t),"peak_kib":int(rss),"diagnostic":se.strip()},so
def union_size(spans):
    limit=0
    total=0
    for pos,n in sorted(spans):
        total+=max(0,pos+n-max(pos,limit))
        limit=max(limit,pos+n)
    return total
data=[]
for file in a.files:
    file=file.resolve();src=file.read_bytes()
    old,osrc=run([helper,"old",file]);new,nsrc=run([root/"NeededUsefulMain.lean","read",file])
    assert old.get("exit")==new.get("exit")==0 and osrc==nsrc,(file,old,new)
    stats,obs=run([helper,"spans",file]);assert stats.get("exit")==0
    spans,words=ast.literal_eval(obs)
    names=[bytes(r).decode() for role,r,s in ast.literal_eval(osrc.replace("false","False").replace("true","True")) if not role]
    left=names[0];right=next(n for n in names if n!=left);opts=[left,right,right,left]
    r=dict(source_name=file.name,sha256=hashlib.sha256(src).hexdigest(),size=len(src),
           old_read=old,new_read=new,trace_entries=len(spans),trace_sum=sum(n for p,n in spans),
           trace_union=union_size(spans),word_count=len(words),word_bytes=sum(words),swap=opts)
    before=work/"old";after=work/"new"
    r["old_set"],_=run([root.parent/"needed-substitution"/"StoredNeededMain.lean",file,before,*opts])
    r["new_set"],_=run([root/"NeededUsefulMain.lean","set",file,after,*opts])
    if r["old_set"].get("exit")==r["new_set"].get("exit")==0:
        assert before.read_bytes()==after.read_bytes()
        r["identical_output_sha256"]=hashlib.sha256(after.read_bytes()).hexdigest()
    assert file.read_bytes()==src
    data.append(r)
out=work/"profile.json";out.write_text(json.dumps(data,indent=2)+"\n");print(out)
