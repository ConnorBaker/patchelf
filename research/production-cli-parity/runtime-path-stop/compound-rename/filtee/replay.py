"""Observe what a filtee contributes before and after a search-path edit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
for name in ["lean", "candidate", "upstream", "work"]:
    p.add_argument("--"+name, required=True, type=Path)
args = p.parse_args()
work=args.work.resolve()
work.mkdir()
environment={k:v for k,v in os.environ.items() if k not in {"LD_LIBRARY_PATH","LD_PRELOAD","LD_AUDIT"}}

def run(*argv):
    return subprocess.check_output(argv,cwd=work,env=environment,text=True).strip()

def invoke(file):
    return json.loads(run(sys.executable,here/"call.py",file))

def strings(file, tag):
    b=file.read_bytes()
    base=struct.unpack_from("<Q",b,40)[0]
    step,n=struct.unpack_from("<HH",b,58)
    rows=[struct.unpack_from("<IIQQQQIIQQ",b,base+i*step) for i in range(n)]
    [dyn]=[r for r in rows if r[1]==6]
    pool=rows[dyn[6]]
    vals={}
    for off in range(dyn[4],dyn[4]+dyn[5],dyn[9]):
        kind,index=struct.unpack_from("<QQ",b,off)
        if kind==0: break
        if kind in [tag,29]:
            address=pool[4]+index
            vals[kind]=(index,b[address:b.index(0,address,pool[4]+pool[5])].decode())
    return vals

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

for obj, value in [("front",13),("provider",42)]:
    run("as","--defsym","RESULT="+str(value),here/"library.s","-o",obj+".o")
run("ld","-shared","--hash-style=both","-soname","libactual.so","provider.o","-o","libactual.so")
report={}
for role,tag in [("filter",0x7fffffff),("auxiliary",0x7ffffffd)]:
    for shared in (True,False):
        key=role+("-shared" if shared else "-disjoint")
        original=work/(key+".so")
        run("ld","-shared","--hash-style=both","--"+role,"libactual.so","-rpath",
            "$ORIGIN:/unused/"+("libactual.so" if shared else "libunused.so"),"front.o","-o",original)
        old=strings(original,tag)
        path_index,path=old[29]
        name_index,name=old[tag]
        assert name=="libactual.so" and (path_index+len(path)==name_index+len(name))==shared
        result=dict(original=digest(original),sourceStrings=old,call=invoke(original))
        assert result["call"]==dict(result=42)
        for name,editor in [("candidate",args.candidate.resolve()),("upstream",args.upstream.resolve())]:
            out=work/(key+"-"+name+".so")
            run(editor,"--set-rpath","$ORIGIN","--output",out,original)
            four=run(args.lean.resolve(),"--run",here/"PathRole.lean",original,out)
            assert four=="(true, true)"
            loaded=invoke(out)
            actual=strings(out,tag)
            assert actual[29][1]=="$ORIGIN"
            if name=="upstream" and shared:
                assert actual[tag][1]=="X"*12
                if role=="auxiliary":
                    assert loaded==dict(result=13)
                else:
                    assert "XXXXXXXXXXXX" in loaded["error"]
            else:
                assert actual[tag][1]=="libactual.so" and loaded==dict(result=42)
            result[name]=dict(output=digest(out),strings=actual,call=loaded,oldFourTagCheck=four)
        report[key]=result
print(json.dumps(report,indent=2))
