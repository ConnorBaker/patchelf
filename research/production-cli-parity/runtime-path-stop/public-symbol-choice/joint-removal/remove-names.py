"""Compare actual declared names, running consumer names and DYNAMIC referents."""
import argparse
import ctypes
import hashlib
import json
import re
import struct
import subprocess
from pathlib import Path

p=argparse.ArgumentParser()
for n in ("editor","fixtures","out"):
    p.add_argument("--"+n,type=Path,required=True)
p.add_argument("--only-extra", action="store_true")
p.add_argument("--extra", action="append", default=[], metavar="LABEL=INPUT")
a=p.parse_args();a.out.mkdir()
def run(args):
    proc=subprocess.run(args,capture_output=True,timeout=60)
    return [proc.returncode,proc.stdout.decode(errors="replace").strip(),proc.stderr.decode(errors="replace").strip()]
def sha(b):return hashlib.sha256(b).hexdigest()
def parse(b):
    phoff,shoff=struct.unpack_from("<QQ",b,32)
    phw,phn,shw,shn,ni=struct.unpack_from("<5H",b,54)
    progs=[struct.unpack_from("<II6Q",b,phoff+i*phw) for i in range(phn)]
    secs=[struct.unpack_from("<II4QII2Q",b,shoff+i*shw) for i in range(shn)]
    def word(off):return struct.unpack_from("<Q",b,off)[0]
    def string(index,pool):
        if index==0:return None
        if index>=pool[5]:raise ValueError("string index outside declared pool")
        x=pool[4]+index
        return b[x:b.index(0,x,pool[4]+pool[5])].hex()
    def symbols(s):
        for off in range(s[4],s[4]+s[5],s[9]):
            yield struct.unpack_from("<IBBHQQ",b,off)
    def rows(off,length):
        out=[]
        for k in range(length//16):
            row=struct.unpack_from("<2Q",b,off+16*k)
            if row[0]==0:return out
            out.append(row)
        raise ValueError("missing terminator")
    name=lambda s:string(s[0],secs[ni])
    pd,=[s for s in progs if s[0]==2]; di,=[i for i,s in enumerate(secs) if s[1]==6]
    s=secs[di];oldva=s[3]; owners={}
    for t in secs:
        if name(t)==b".got".hex():owners["GOT0"]=word(t[4])
        if t[1]!=2:continue
        for n,info,other,idx,value,size in symbols(t):
            if info%16==3 and idx==di:owners["sectionSymbol"]=value
            if string(n,secs[t[6]])==b"_DYNAMIC".hex():owners["dynamicSymbol"]=value
    declared=[[string(y[0],secs[t[6]]) for y in symbols(t)] for t in secs if t[1]==11]
    return dict(declared=declared,root=s[3],programRoot=pd[3],owners=owners,
                declaredRows=rows(s[4],s[5]),runtimeRows=rows(pd[2],pd[5]))
def observe(f):
    rc,s,e=run([a.fixtures/"app",f]);assert rc==0,(f,s,e)
    m=re.fullmatch(r"count=(\d+) ordinal=1 nameIndex=(\d+) name=(.*)",s);assert m,s
    return dict(sha=sha(f.read_bytes()),guestName=None if int(m[2])==0 else m[3],guestIndex=int(m[2]),count=int(m[1]),**parse(f.read_bytes()))
names=["disjoint","runtime-equal","same-empty","same-spelling","runtime-live","aligned-same","aligned-shadow","page-same","page-shadow"]
inputs={} if a.only_extra else {label:a.fixtures/(label+".so") for label in names}
for extra in a.extra:
    label,path=extra.split("=",1)
    if not re.fullmatch("[a-zA-Z0-9_-]+",label) or label in inputs:
        p.error("extra inputs require unique alphanumeric, hyphen or underscore labels")
    inputs[label]=Path(path)
out={}
for label,f in inputs.items():
    orig=observe(f);result={}
    for action,opts in [("sole",[]),("print",["--print-rpath"]),("abi",["--set-os-abi","linux","--print-rpath"])]:
        t=a.out/(label+"-"+action+".so");t.write_bytes(b"sentinel")
        cmd=run([a.editor,*opts,"--remove-rpath","--output",t,f]); record={"command":cmd}
        if cmd[0]!=0:assert t.read_bytes()==b"sentinel"
        else:
            new=observe(t);record["after"]=new
            record["retainsNames"]=orig["declared"]==new["declared"] and orig["guestName"]==new["guestName"]
            record["retainsRoles"]=all(old!=orig["root"] or new["owners"][k]==new["root"] for k,old in orig["owners"].items())
            record["filtersBoth"]=all(new[key]==[r for r in orig[key] if r[0] not in (15,29)] for key in ("declaredRows","runtimeRows"))
            again=t.with_suffix(".again");repeat=run([a.editor,"--remove-rpath","--output",again,t])
            record["identity"]=repeat[0]==0 and again.read_bytes()==t.read_bytes()
        assert orig["sha"]==sha(f.read_bytes())
        result[action]=record
    out[label]={"before":orig,"actions":result}
if a.only_extra:
    print(json.dumps(out,indent=2))
    raise SystemExit(0)
f=a.fixtures/"base.so";t=a.out/"renamed.so";t.write_bytes(b"sentinel")
mapping=a.out/"rename.txt";mapping.write_text("stub renamed\n")
cmd=run([a.editor,"--print-rpath","--remove-rpath","--rename-dynamic-symbols",mapping,"--output",t,f])
item={"command":cmd}
if cmd[0]==0:
    handle=ctypes.CDLL(str(t));item["resolvedRenamed"]=hasattr(handle,"renamed");item["resolvedOld"]=hasattr(handle,"stub")
    item["fresh"]=observe(t);item["printed"]=run([a.editor,"--print-rpath",t])
else:assert t.read_bytes()==b"sentinel"
out["explicitRename"]=item
print(json.dumps(out,indent=2))
