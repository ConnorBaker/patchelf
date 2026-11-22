"""Warm three-module source reverse. Reuse the normal command and independent live guest."""
import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
REPO = next(p.parent for p in HERE.parents if p.name == "research")
SOURCE = Path("/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib/ld-linux-aarch64.so.1")
BASH = Path("/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash")
BASE = "fabc9946909fcef9f580669727a660fcfb23b0ac"
CHANGED = ["Patchelf.Elf.BootstrapPrefix","Patchelf.CLI.Flags","Patchelf.Main"]

def sha(b):
    return hashlib.sha256(b).hexdigest()

def load(name,path):
    spec = importlib.util.spec_from_file_location(name,path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ["lean","prefix","prior"]:
        p.add_argument(name,type=lambda s:Path(s).resolve())
    a=p.parse_args()
    assert sha(a.prior.read_bytes())=="4b6a59eaf0af2b92e280c37d9685d3448d14c59577f272c95f28b84d2454c0b6"
    bindings=json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
    with tempfile.TemporaryDirectory(prefix="elf-store-") as tmp:
        d=Path(tmp); lib=d/"lib"; src=d/"src"; cases=d/"cases";cases.mkdir()
        for n,item in bindings.items():
            name=n.replace(".","/")
            for ext,digest in item["facets"].items():
                dst=lib/(name+ext)
                dst.parent.mkdir(parents=True,exist_ok=True)
                if n in CHANGED: continue
                donor=a.prefix/(name+ext)
                assert sha(donor.read_bytes())==digest,(n,ext)
                try: os.link(donor.resolve(),dst)
                except OSError: shutil.copyfile(donor,dst)
        def git(path):
            return sp.check_output(["git","show",BASE+":"+path],cwd=REPO)
        src.mkdir(); (d/"version").write_bytes(git("version"))
        for n in CHANGED:
            f=Path(n.replace(".","/")+".lean"); s=src/f;s.parent.mkdir(parents=True,exist_ok=True)
            s.write_bytes((HERE/"BootstrapPrefix.lean").read_bytes() if n==CHANGED[0] else git("lean/"+str(f)))
            if n==CHANGED[1]:
                sp.run(["patch","--silent","-p1","-i",HERE/"flags.patch"],cwd=src,check=True)
            assert sha(s.read_bytes())==bindings[n]["src"]
            out=(lib/f).with_suffix(".olean")
            sp.run([a.lean,"-DwarningAsError=true","-o",out,f],cwd=src,
                   env={**os.environ,"LEAN_PATH":str(lib)},check=True)
            for ext,digest in bindings[n]["facets"].items():
                assert sha((lib/(n.replace(".","/")+ext)).read_bytes())==digest,(n,ext)
        load("geom",HERE.parent/"load-routing/replay.py").fixtures(cases,SOURCE)
        for x,y in [("unequal","alias-one"),("unmoved","adjacent-control-one"),("equal","equal-owner")]:
            (cases/x).rename(cases/y)
        sys.path.insert(0,str(HERE.parent/"root-review"))
        from ordinary import trial
        actual=trial(a.lean,lib,HERE.parent/"Run.lean",SOURCE,BASH,cases)
        assert actual==json.loads((HERE/"ordinary.json").read_text())
        b=bytearray(SOURCE.read_bytes()); b[0x20980:0x2098c]=bytes.fromhex("a00480d2a80b80d2010000d4")
        (cases/"standalone").write_bytes(b)
        rw,=[r for r in load("cells",HERE/"cells.py").roots(bytes(b))[0] if r[:2]==(1,6)]
        b[rw[2]//4096*4096:rw[2]]=b"x"*(rw[2]%4096)
        (cases/"standalone-full").write_bytes(b)
        kit,=(REPO/"research").rglob("independent-bootstrap/inputs.tar.xz")
        with tarfile.open(kit) as ar:
            for n in ["policy0","policy1"]:(cases/n).write_bytes(ar.extractfile(n).read())
        for f in cases.iterdir():f.chmod(0o755)
        obs={}; captures={}
        expected=json.loads((HERE/"nonloader.json").read_text())
        for k in ["standalone","standalone-full","policy0","policy1","libz"]:
            file=cases/k if k!="libz" else Path("/usr/lib/aarch64-linux-gnu/libz.so.1.3")
            for label,cmd in [("before",[a.prior]),("storage",[a.lean,"--run",HERE.parent/"Run.lean"])]:
                out=d/"out";out.write_bytes(b"sentinel");out.chmod(0o750);st=out.stat()
                c=sp.run([*cmd,"--add-rpath","$ORIGIN/../lib","--output",out,file],capture_output=True,
                    timeout=45,env={"LEAN_PATH":str(lib),"PATH":os.defpath,"LC_ALL":"C"})
                b=out.read_bytes();r=dict(rc=c.returncode,error=c.stderr.decode().strip(),sha=sha(b),
                    sentinel=b==b"sentinel" and st.st_mtime_ns==out.stat().st_mtime_ns)
                if k.startswith("standalone"):
                    r["direct_before"]=sp.run([file],timeout=5).returncode
                    if not c.returncode:r["direct_after"]=sp.run([out],timeout=5).returncode
                obs[str((k,label))]=r
                if not c.returncode and k!="libz":captures[k+"-"+label]=load("cells",HERE/"cells.py").cmp(file,out)
        assert obs==expected
        assert captures==json.loads((HERE/"storage.json").read_text())
        print(f"{len(bindings)} modules; all four facets of each; seven glibc and ten other command comparisons passed")

if __name__=="__main__":main()
