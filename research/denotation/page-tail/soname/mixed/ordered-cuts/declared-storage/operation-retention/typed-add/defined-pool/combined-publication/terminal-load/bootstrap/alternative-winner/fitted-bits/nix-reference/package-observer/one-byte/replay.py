"""Re-elaborate the SDK-only proof and compare complete byte-for-byte published files."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
def sha(data):
    return hashlib.sha256(data).hexdigest()
def packed(path):
    return json.loads(gzip.decompress(path.read_bytes()))
def replay(sdk,w,bench):
    env=os.environ | {"PATH":str(sdk)+os.pathsep+os.environ["PATH"],"LEAN_PATH":str(w)}
    def run(args):
        return subprocess.run(args,cwd=w,env=env,text=True,capture_output=True,check=True).stdout.strip()
    sources={}
    strict=["-DwarningAsError=true","-DmaxHeartbeats=200000"]
    for n in ["FileByte","Infix","Windows"]:
        f=w/(n+".lean")
        shutil.copyfile(HERE/f.name,f)
        run([sdk/"lean",*strict,"-o",n+".olean",f.name])
        sources[n]={"source":sha(f.read_bytes()),"facet":sha((w/(n+".olean")).read_bytes()),
                    "lines":len(f.read_text().splitlines())}
    for n in ["Infix","Windows"]:
        run([sdk/"leanchecker","--fresh",n])
    audit=run([sdk/"lean",*strict,HERE/"Audit.lean"])
    props=packed(HERE.parents[1]/"verified.json.gz")
    observed=json.loads((HERE.parent/"windows.json").read_bytes())
    masks=packed(HERE.parents[1]/"mask-choice/results.json.gz")
    key=Path(props["registered"]["last31.so"]["references"][0]).name[:32]
    last=props["registered"]["last31-mask255"]
    def existing(record,field):
        path=Path(record[field]);assert sha(path.read_bytes())==record["sha256"];return path
    base=existing(last,"output")
    shifted=existing(observed["overlap-115"],"registered")
    separate=existing(observed["separated-115"],"registered")
    disjoint=w/"uneditable-copy";disjoint.write_bytes(base.read_bytes()+key.encode())
    # Any file offset can contain the two neighbor fragments, including one in a newly placed span.
    move=w/"moved-window"
    move.write_bytes(b'prefix'+shifted.read_bytes()[451:514]+b'suffix')
    rows={}
    for label,src,p,mask,wanted in [
            ("last31",base,456,191,masks["masks"]["191"]),
            ("whole-byte",base,456,255,None),
            ("shifted",shifted,482,191,None),
            ("separate",separate,482,191,observed["separated-51"]["sha256"]),
            ("different-origin",move,37,191,None),
            ("disjoint",disjoint,456,0,None)]:
        out=w/"written"
        out.unlink(missing_ok=True)
        value=run([sdk/"lean","--run",HERE/"Cases.lean",src,key,str(p),str(mask),out])
        validated=sha(out.read_bytes()) if out.exists() else None
        assert validated==wanted,(label,value,validated,wanted)
        rows[label]={"input":sha(src.read_bytes()),"position":p,"mask":mask,
                     "returned":validated,"solver":value}
        if bench:
            for mode in ["solve","direct"]:
                r=run([sdk/"lean","--run",HERE/"Bench.lean",mode,src,key,str(p),str(mask)]).splitlines()
                rows[label][mode+"Ns"]=int(r[1])
    return {"sdk":sha((sdk/"lean").read_bytes()),"sources":sources,"audit":audit,"key":key,"cases":rows}

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk",type=Path)
    p.add_argument("--bench",action="store_true")
    a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix="nix-single-byte-") as tmp:
        print(json.dumps(replay(a.sdk.resolve(),Path(tmp),a.bench),indent=2,sort_keys=True))
