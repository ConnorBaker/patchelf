"""Run the joint PPC64BE path/provider edit against a real guest loader."""
import argparse
import hashlib
import json
import os
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for key in ("exe","fixture","provider","loader","qemu","oracle"):
    parser.add_argument("--"+key,type=Path,required=True)
args=parser.parse_args()
exe,src,provider,loader,qemu,oracle=(p.resolve() for p in vars(args).values())
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
env={"PATH":os.defpath,"LC_ALL":"C"}
results={"inputs":{key:sha(p) for key,p in vars(args).items()},"operations":{}}
with tempfile.TemporaryDirectory(prefix="foreign-needed-guest-") as name:
    wd=Path(name)
    def run(key,command,want=0):
        c=subprocess.run(command,cwd=wd,env=env,timeout=6,capture_output=True)
        row={"code":c.returncode,"out":os.fsdecode(c.stdout).replace(name,"$WORK"),"err":os.fsdecode(c.stderr).replace(name,"$WORK")}
        results["operations"][key]=row
        if c.returncode!=want: raise ValueError((key,row,want))
        return c.stdout
    assert sha(src)=="306b413d09dbdc99e2b86e1d6b0f0b0e5492a3a762a2b90739cc1b77c66eef74"
    old = subprocess.check_output([oracle,"--print-rpath",src]).rstrip(b"\n")
    interp = subprocess.check_output([oracle,"--print-interpreter",src]).decode().strip()
    assert interp.startswith("/nix/store/") and ".." not in Path(interp).parts
    sysroot=wd/"root"
    ld=sysroot/interp[1:];ld.parent.mkdir(parents=True);shutil.copy2(loader,ld)
    b=bytearray(src.read_bytes());assert b.count(old)==1
    raw=b"\xff"+old[1:];b[b.index(old)]=255
    base=wd/"base";base.write_bytes(b);base.chmod(0o755)
    assert b[0x380:0x390].hex()=="4e800020000000000000000000000000"
    b[0x380:0x390]=bytes.fromhex("380000013860002a4400000200000000")
    live=wd/"entry42";live.write_bytes(b);live.chmod(0o755)
    tail=wd/"tail";tail.mkdir();shutil.copy2(provider,tail/"test.so")
    add=["--add-rpath","tail"]
    pair=["--replace-needed","libtest.so","test.so"]
    run("before",[qemu,"-L",sysroot,live],127)
    for kind,opts in [("path-only",add),("provider-only",pair)]:
        out=wd/kind
        run(kind,[exe,*opts,"--output",out,live])
        run(kind+"-launch",[qemu,"-L",sysroot,out],127)
    for role,source in [("original-entry",base),("exit42",live)]:
        for kind,tool in [("candidate",exe),("upstream",oracle)]:
            label=role+"-"+kind;out=wd/label
            run(label+"-edit",[tool,*add,*pair,"--output",out,source])
            assert run(label+"-path",[oracle,"--print-rpath",out])==raw+b":tail\n"
            assert run(label+"-needed",[oracle,"--print-needed",out])==b"test.so\n"
            assert b"test.so => tail/test.so" in run(label+"-lookup",[qemu,loader,"--list",out])
            if role=="exit42":run(label+"-launch",[qemu,"-L",sysroot,out],42)
            results.setdefault("outputs",{})[label]=sha(out)
    bad=wd/"broken";bad.write_bytes(base.read_bytes()[:96])
    for kind,opts,reason in [
        ("unavailable",[*add,"--replace-needed","libtest.so","unavailable-provider.so",base],None),
        ("literal-at",[*add,"--replace-needed","libtest.so","@absent-response",base],None),
        ("missing-rpath-response",["--add-rpath","@absent-response",*pair,base],None),
        ("missing-replacement-operand",[base,"--replace-needed","libtest.so"],"missing argument"),
        ("malformed-ELF",[*add,*pair,bad],None)]:
        for existing in [False,True]:
            dest=wd/(kind+str(existing))
            if existing:dest.write_bytes(b"preserve")
            key=kind+("-existing" if existing else "-absent")
            run(key,[exe,"--output",dest,*opts],1)
            if reason: assert reason in results["operations"][key]["err"]
            assert dest.read_bytes()==b"preserve" if existing else not dest.exists()
    assert sha(base)==hashlib.sha256(src.read_bytes().replace(old,raw)).hexdigest()
print(json.dumps(results,indent=2,ensure_ascii=True))
