"""Verify the two changed modules and the reached public decisions on a matched lower."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess as sp
import tempfile

from replay import ROOT, SOURCE, layout, rows, run

DIRECT = "b7d5e02535663dbdb275a6f6384665fdbb2e8f55"
sha = lambda b: hashlib.sha256(b).hexdigest()
parser = argparse.ArgumentParser(description=__doc__)
for flag in ("product","flat","sdk"):
    parser.add_argument("--"+flag,type=Path,required=True)
args=parser.parse_args()
git,flat,sdk=(f.resolve() for f in (args.product,args.flat,args.sdk))
meta=json.loads((ROOT/"bindings.json").read_text())
ledger=json.loads(gzip.decompress((ROOT.parents[2]/"main.json.gz").read_bytes()))
def gitfile(path):return sp.check_output(["git","-C",git,"show",DIRECT+":"+path])

with tempfile.TemporaryDirectory(prefix="reached-path-") as temp:
    w=Path(temp);lib=w/"lean"
    for loc,digest in ledger["files"].items():
        key=loc.split("lib/lean/")[-1]
        if key.split(".")[0] in ["Patchelf/CLI/Flags","Patchelf/Main"]:continue
        src=flat/key
        assert sha(src.read_bytes())==digest,key
        out=lib/key
        out.parent.mkdir(parents=True,exist_ok=True)
        if not out.exists():out.symlink_to(src)
        if src.suffix==".olean" and src.with_suffix(".olean.private").exists():
            private=out.with_suffix(".olean.private")
            if not private.exists():private.symlink_to(src.with_suffix(".olean.private"))
    for key in ["Patchelf/CLI/Flags","Patchelf/Main"]:
        (lib/(key+".lean")).write_bytes(gitfile("lean/"+key+".lean"))
    (w/"version").write_bytes(gitfile("version"))
    sp.run(["patch","-p1","-i",ROOT/"reached.patch"],cwd=w,check=True)
    env=dict(os.environ,LEAN_PATH=str(lib))
    for key in ("Patchelf/CLI/Flags","Patchelf/Main"):
        sp.run([sdk/"lean","-DwarningAsError=true","-o",key+".olean",key+".lean"],cwd=lib,env=env,check=True)
    for key,digest in meta["changed"].items():assert sha((lib/key).read_bytes())==digest,key
    (w/"Run.lean").write_text("import Patchelf.Main\n")
    exe=w/"main";exe.write_text("#!/bin/sh\nexec env "+shlex.quote("LEAN_PATH="+str(lib))+" "+
        shlex.join([str(sdk/"lean"),"--run",str(w/"Run.lean")])+' "$@"\n');exe.chmod(0o700)
    saved=json.loads(gzip.decompress((ROOT/"results.json.gz").read_bytes()))
    assert json.loads(json.dumps(run(exe,w)))==saved["reached"]
    for key,rec in json.loads((ROOT.parent.parent/"first-failures.json").read_text()).items():
        f=w/"source";f.write_bytes(gzip.decompress((ROOT.parent.parent/(key+".elf.gz")).read_bytes()))
        out=w/"first";sp.run([exe,*rec["argv"][:-3],"--output",out,f],check=True)
        assert sha(out.read_bytes())==meta["first"][key]
    original=bytearray(gzip.decompress(SOURCE.read_bytes()));struct.pack_into("<Q",original,65016,126)
    src=w/"alias";src.write_bytes(original);out=w/"raw"
    observed=sp.check_output([sdk/"lean","--run",ROOT/"Final.lean",src,out],env=env,text=True)
    assert observed.splitlines()==meta["endpoints"] and src.read_bytes()==original
    b=out.read_bytes();assert sha(b)==meta["countedSha"]
    refs=rows(b);pool=layout(b)[2]
    assert [(t,pool[v:v+5]) for t,_,v,_ in refs if t in (15,29)]==[(29,b"/s\0t\0"),(15,b"/earl")]
    print("36 public decisions, four original first outputs, final refusal and counted publication matched.")
