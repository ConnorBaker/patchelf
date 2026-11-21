"""Check the two ELF32 name-index producers from the exact 912 source/VM tier."""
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
parent = packet.parent / "std-grouping"
lower, sdk = [Path(x).resolve() for x in sys.argv[1:3]]
timed = "--timing" in sys.argv[3:]
ledger = json.loads(gzip.decompress((parent / "product.gz").read_bytes()))
for name, row in ledger.items():
    p = lower / name.replace(".","/")
    for ext, expected in {".lean":row["source"],**row["facets"]}.items():
        assert hashlib.sha256(p.with_suffix(ext).read_bytes()).hexdigest()==expected,(name,ext)
    assert all(ledger[k]["facets"][".olean"]==v for k,v in row["direct"].items())

def execute(cmd, paths, cwd):
    env = dict(os.environ,PATH=str(sdk)+":"+os.environ["PATH"],LEAN_PATH=":".join(map(str,paths)))
    subprocess.run(cmd,check=True,env=env,cwd=cwd)

with tempfile.TemporaryDirectory(prefix="needed-spelling-") as name:
    d=Path(name)
    (d/"lower").symlink_to(lower,target_is_directory=True)
    (d/"version").write_text("0.19.3\n")
    for p in packet.glob("*.lean"):
        shutil.copy(p,d)
    shutil.copy(parent/"grow.py",d)
    shutil.copy(packet/"family.py",d)
    for f,s in [("split.gz","witnessed.split"),("expected.gz","witnessed.split.suffix-joint")]:
        (d/s).write_bytes(gzip.decompress((parent/f).read_bytes()))
    for n in [32,128,256]:
        for x,y in [("witnessed.split",f"many-{n}"),("witnessed.split.suffix-joint",f"want.{n}")]:
            execute([sys.executable,"grow.py",x,str(n),y],[],d)
    execute([sys.executable,"family.py"],[],d)
    for m in ["Inverse","HashInverse","Image"]:
        execute([sdk/"lean","-DwarningAsError=true","-o",m+".olean",m+".lean"],[d,lower],d)
        execute([sdk/"leanchecker",m],[d,lower],d)
    for tier,m,fun in [("compact","Inverse","named"),("compactHash","HashInverse","hashed"),("image","Image","projected")]:
        t=d/tier
        for name,row in ledger.items():
            p=Path(name.replace(".","/"))
            (t/p).parent.mkdir(parents=True,exist_ok=True)
            if name=="Patchelf.CLI.Flags":
                shutil.copy((lower/p).with_suffix(".lean"),(t/p).with_suffix(".lean"))
            else:
                for ext in [".lean",*row["facets"]]:
                    (t/p).with_suffix(ext).symlink_to((lower/p).with_suffix(ext))
        execute(["patch","-p2","-i",packet/(tier+".patch")],[],t)
        execute([sdk/"lean","-DwarningAsError=true","-o","Patchelf/CLI/Flags.olean","Patchelf/CLI/Flags.lean"],[t],t)
        body=(d/(m+".lean")).read_text().split("def "+fun+" (")[1].split("theorem ")[0]
        (d/"Binding.lean").write_text("import Patchelf.CLI.Flags\nnamespace Patchelf.CLI.Inverse\nopen Patchelf.Elf ClassView\ndef witness ("+body+"theorem bound : witness src f pos rows old e = neededSlots src f pos rows old e := rfl\nend Patchelf.CLI.Inverse\n")
        execute([sdk/"lean","-DwarningAsError=true","Binding.lean"],[t],d)
    bridge=subprocess.check_output([sys.executable,packet/"actual-bridge.py",d/"Image.lean",lower/"Patchelf/CLI/Flags.lean"])
    (d/"ImageCompat.lean").write_bytes(bridge)
    execute([sdk/"lean","-DwarningAsError=true","-o","ImageCompat.olean","ImageCompat.lean"],[d/"image"],d)
    execute([sdk/"leanchecker","ImageCompat"],[d,d/"image"],d)
    for p in [lower,d/"compact",d/"compactHash",d/"image"]:
        for module,args in [("Early",["witnessed.split"]),("Counted",["witnessed.split"]),("Distinct",["unique","want.unique"]),("Oracle",["witnessed.split"])]:
            execute([sdk/"lean","-DwarningAsError=true","--run",module+".lean",*args],[p],d)
    for key,text in [("witnessed.split","libfoo.so"),("many-256","libfoo.so"),("unique","bar.so"),("no-common","libfoo.so")]:
        execute([sdk/"lean","--run","InverseCount.lean",key,text],[lower],d)
    if timed:
        for driver in ["final-bench.py","measure-producer.py"]:
            for suffix in [[],["--image"]]:
                subprocess.run([sys.executable,packet/driver,*suffix],env=dict(os.environ,D=str(d),K=str(sdk)),cwd=d,check=True)
    else:
        for p in [lower,d/"compact",d/"compactHash",d/"image"]:
            execute([sdk/"lean","--run","FamilyBench.lean",d],[p],d)
