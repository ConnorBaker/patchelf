"""Replay against the verified flat 912 product tier and the Lean 4.29.1 bin directory."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

packet = Path(__file__).resolve().parent
lower, sdk = (Path(v).resolve() for v in sys.argv[1:])
ledger = json.loads(gzip.decompress((packet / "product.gz").read_bytes()))
for name, row in ledger.items():
    p = lower / name.replace(".", "/")
    for ext, h in {".lean": row["source"], **row["facets"]}.items():
        assert hashlib.sha256(p.with_suffix(ext).read_bytes()).hexdigest() == h, (name, ext)
    assert all(ledger[n]["facets"][".olean"] == h for n, h in row["direct"].items())

def run(cmd, paths, cwd):
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=os.pathsep.join(map(str,paths)))
    subprocess.run(cmd, env=env, cwd=cwd, check=True)

with tempfile.TemporaryDirectory(prefix="needed-index-groups-") as tmp:
    d = Path(tmp)
    for p in packet.glob("*.lean"):
        shutil.copy(p,d)
    for f,g in [("split.gz","witnessed.split"),("expected.gz","witnessed.split.suffix-joint")]:
        (d/g).write_bytes(gzip.decompress((packet/f).read_bytes()))
    for n in [32,128,256]:
        for before,after in [("witnessed.split",f"many-{n}"),("witnessed.split.suffix-joint",f"want.{n}")]:
            subprocess.run([sys.executable,packet/"grow.py",d/before,str(n),d/after],check=True)
    (d/"version").write_text("0.19.3\n")
    for tier,fn,patch in [("experiment","bucketSolve","grouping.patch"),("fast","fastSolve","fast.patch")]:
        t=d/tier
        for name,row in ledger.items():
            p=Path(name.replace(".","/"))
            (t/p).parent.mkdir(parents=True,exist_ok=True)
            if name=="Patchelf.CLI.Flags":
                shutil.copy((lower/p).with_suffix(".lean"),(t/p).with_suffix(".lean"))
            else:
                for ext in [".lean",*row["facets"]]:
                    (t/p).with_suffix(ext).symlink_to((lower/p).with_suffix(ext))
        subprocess.run(["patch","-p2","-i",packet/patch],cwd=t,check=True)
        run([sdk/"lean","-DwarningAsError=true","-o","Patchelf/CLI/Flags.olean","Patchelf/CLI/Flags.lean"],[t],t)
        (d/"Bound.lean").write_bytes(subprocess.check_output([sys.executable,packet/"Link.py",fn],cwd=d))
        run([sdk/"lean","-DwarningAsError=true","Bound.lean"],[t],d)
    for m in ["Bucket","Fast","Offers"]:
        run([sdk/"lean","-DwarningAsError=true","-o",m+".olean",m+".lean"],[d,lower],d)
        run([sdk/"leanchecker",m],[d,lower],d)
    run([sdk/"lean","--run","Cases.lean","witnessed.split","witnessed.split.suffix-joint"],[d,lower],d)
    for x,y in [("witnessed.split","witnessed.split.suffix-joint")]+[(f"many-{n}",f"want.{n}") for n in [32,128,256]]:
        run([sdk/"lean","--run","Reaches.lean",x,y],[d,lower],d)
    (d/"lower").symlink_to(lower,target_is_directory=True)
    subprocess.run([sys.executable,packet/"measure.py"],cwd=d,env=dict(os.environ,D=str(d),K=str(sdk)),check=True)
