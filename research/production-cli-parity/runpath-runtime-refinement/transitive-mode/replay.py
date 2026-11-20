"""Exercise RUNPATH and RPATH on the same typed dependency chain and ELF bytes."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys

p=argparse.ArgumentParser(description=__doc__)
for k in ["out","assembler","linker","host-libs","guest","qemu","lean","imports","patchelf","upstream"]:
    p.add_argument("--"+k,type=Path,required=True)
p.add_argument("--candidate", action="store_true",help="Assert the requested mode after every candidate success and require all eight to succeed.")
a=p.parse_args()
d=a.out.resolve(); d.mkdir(parents=True,exist_ok=False)
here=Path(__file__).resolve().parent
prior=here.parent/"shadow-string-support"
env={"PATH":"/usr/bin:/bin","LANG":"C"}
def call(args,cwd=d,extra=None,check=True):
    return subprocess.run(args,cwd=cwd,env=env|(extra or {}),capture_output=True,text=True,check=check,timeout=90)
def tool(kind,*args):
    return call([kind.resolve(),*args],extra={"LD_LIBRARY_PATH":str(a.host_libs.resolve())})
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
for name,code in (("a",35),("override",88)):
    (d/name).mkdir()
    tool(a.assembler,"--defsym",f"result={code}","-o",name+"/leaf.o",here/"leaf.s")
    tool(a.linker,"--build-id=none","-shared","-soname","libpatchmodeleaf.so","-o",
         name+"/libpatchmodeleaf.so",name+"/leaf.o")
tool(a.assembler,"-o","middle.o",here/"middle.s")
for output,option in (("middle-nopath.so",[]),("middle-own.so",["-rpath","$ORIGIN"])):
    tool(a.linker,"--build-id=none","-shared","-soname","libchoice.so",*option,
         "-o",output,"middle.o","-La","-lpatchmodeleaf")
shutil.copy2(d/"middle-nopath.so",d/"a/libchoice.so")
tool(a.assembler,"-o","app.o",prior/"inputs/app.s")
tool(a.linker,"--build-id=none","-pie","--dynamic-linker","/lib/ld-linux.so.2","--section-start=.dynstr=0x8000",
     "-rpath","$ORIGIN/a","-rpath-link","a","-o","main-run","app.o","-La","-lchoice")
(d/"shadow-seed").write_bytes(gzip.decompress((prior/"inputs/shadow.gz").read_bytes()))
(d/"seed").mkdir()
call([sys.executable,prior/"make.py",d/"shadow-seed",d/"seed"])
shutil.copy2(d/"seed/dyn-same",d/"shadow-run")
for family in ("main","shadow"):
    data=bytearray((d/(family+"-run")).read_bytes())
    tables=[0x3f54] if family=="main" else [0x3f54,0x6f54]
    for table in tables:
        assert struct.unpack_from("<II",data,table+8)==(29,21)
        struct.pack_into("<I",data,table+8,15)
    src=d/(family+"-rp");src.write_bytes(data);src.chmod(0o755)

def loader(path):
    answers=[]
    for explicit in (False,True):
        cmd=[a.qemu.resolve(),"-L",a.guest.resolve()]
        if explicit:cmd+=["-E","LD_LIBRARY_PATH="+str(d/"override")]
        res=call([*cmd,path],cwd="/",check=False)
        if res.returncode==127:assert "libpatchmodeleaf.so" in res.stderr
        answers.append(res.returncode)
    return answers

report={"files":{},"commands":{},"middleOwn":{},"toolHashes":{"leanCLI":digest(a.patchelf),"C":digest(a.upstream)}}
modeFiles=[]
for family in ("main","shadow"):
    for sourceMode in ("run","rp"):
        name=family+"-"+sourceMode; src=d/name; modeFiles.append(name)
        report["files"][name]=[digest(src),loader(src)]
        assert report["files"][name][1]==([35,35] if sourceMode=="rp" else [127,88])
        for program,exe in (("lean",a.patchelf),("C",a.upstream)):
            for targetMode in ("run","rp"):
                target=name+"-"+program+"-"+targetMode;out=d/target
                cmd=[exe.resolve(),*(["--force-rpath"] if targetMode=="rp" else []),"--set-rpath","$ORIGIN/a","--output",out,src]
                res=call(cmd,check=False)
                record={"status":res.returncode,"diagnostic":res.stderr}
                if res.returncode==0:
                    out.chmod(0o755);actual=loader(out);modeFiles.append(target)
                    record.update(sha=digest(out),same=out.read_bytes()==src.read_bytes(),loader=actual)
                    if sourceMode==targetMode:assert record["same"]
                    if a.candidate and program=="lean":assert actual==([35,35] if targetMode=="rp" else [127,88]),target
                else:
                    assert not out.exists()
                    if a.candidate and program=="lean":raise ValueError((target,res.stderr))
                report["commands"][target]=record
shutil.copy2(d/"middle-own.so",d/"a/libchoice.so")
for name in ("main-run","main-rp"):
    report["middleOwn"][name]=loader(d/name)
    assert report["middleOwn"][name]==[35,88]
shutil.copy2(d/"middle-nopath.so",d/"a/libchoice.so")
text=call([a.lean.resolve(),"-DwarningAsError=true","--run",prior/"DynRoots.lean",*modeFiles],
          extra={"LEAN_PATH":str(a.imports.resolve())}).stdout
report["actualSectionAndRuntime"]=text
if a.candidate:
    for family in ("main","shadow"):
        for initial in ("run","rp"):
            for final,tag in (("run",29),("rp",15)):
                label=family+"-"+initial+"-lean-"+final
                part=text.split('("'+label+'",')[1].split('\n("',1)[0]
                assert part.count(f'({tag}, some "$ORIGIN/a")')==2,(label,part)
output=json.dumps(report,indent=2)+"\n"
(d/"actual.json").write_text(output)
baseline=here/"observed.json.gz"
if baseline.exists() and not a.candidate:
    assert json.loads(gzip.decompress(baseline.read_bytes()))==report
print("Checked all sixteen ordinary commands, source modes, loader environments and both actual file interpretations.")
