"""Additional original-only inputs for the ordinary SONAME/ADD placement experiment."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess as sp
import sys

def digest(b):
    return hashlib.sha256(b).hexdigest()

def variants(src):
    so,=struct.unpack_from("<Q",src,40)
    count,=struct.unpack_from("<H",src,60)
    d=next(i for i in range(so,so+count*64,64) if struct.unpack_from("<I",src,i+4)[0]==6)
    off,size=struct.unpack_from("<QQ",src,d+24)
    stop=next(i for i in range(off,off+size,16) if struct.unpack_from("<Q",src,i)[0]==0)
    ph,=struct.unpack_from("<Q",src,32)
    n,=struct.unpack_from("<H",src,56)
    pd=next(i for i in range(ph,ph+56*n,56) if struct.unpack_from("<I",src,i)[0]==2)
    for kind,rows in [("absent",[]),("flags",[(0x6ffffffb,0)]),("debug",[(21,0)]),("both",[(21,0),(0x6ffffffb,0)])]:
        b=bytearray(src)
        for i,row in enumerate(rows):
            struct.pack_into("<QQ",b,stop+16*i,*row)
        yield kind+"-positive",bytes(b)
        length=stop-off+16*(len(rows)+1)
        struct.pack_into("<Q",b,d+32,length)
        struct.pack_into("<QQ",b,pd+32,length,length)
        yield kind+"-zero",bytes(b)

def run(root,lean,editor):
    outputs={}
    original=(root/"first/60-cli-path-occurrences/source").read_bytes()
    for case,b in variants(original):
        p=root/"extra"/case;p.mkdir(parents=True,exist_ok=True)
        src=p/"source";src.write_bytes(b)
        for name,args in [("alone",[]),("add",["--add-needed","libother.so"]),("policy",["--add-debug-tag","--no-default-lib","--force-rpath","--set-rpath","/s"])]:
            out=p/name
            sp.run([*editor,"--set-soname","changed",*args,"--output",out,src],check=True)
            data=out.read_bytes()
            outputs[case+":"+name]=[len(data),digest(data)]
            assert src.read_bytes()==b
    src=(root/"first/61-cli-program-roles/source").read_bytes()
    guest_source=sp.check_output(["git","-C",sys.argv[1],"show","e3ba641fd:lean/tests/cases/61-cli-program-roles.sh"],text=True)
    guest=guest_source.split("probe=r'''",1)[1].split("'''",1)[0]
    names=[]
    for case,trailer in [("text",b"PACKAGETRAILER!!"),("nul",b"\0ACKAGETRAILER!!"),("zeros",bytes(16))]:
        p=root/"extra"/case;p.mkdir(exist_ok=True)
        b=src+trailer;(p/"source").write_bytes(b)
        out=p/"output"
        sp.run([*editor,"--add-needed","libc.so.6","--output",out,p/"source"],check=True)
        data=out.read_bytes()
        assert data.endswith(trailer) and (not any(trailer) or data.count(trailer)==1)
        old=struct.unpack_from("<Q",src,40)[0];new=struct.unpack_from("<Q",data,40)[0];size=64*struct.unpack_from("<H",src,60)[0]
        assert new!=old and data[old:old+size]==src[old:old+size] and (p/"source").read_bytes()==b
        assert json.loads(sp.check_output([sys.executable,"-c",guest,out]))==[47,[[1,"libc.so.6"],[29,"/old"]]]
        outputs[case]=[len(data),digest(data)];names.append(str(p))
    observed=sp.check_output([lean,"--run",Path(__file__).parent/"Reads.lean",*names],text=True)
    assert observed.count("retain=Except.ok (); place=Except.ok true")==len(names)
    return outputs

if __name__=="__main__":
    result=run(Path.cwd(),sys.argv[2],[sys.argv[2],"--run",Path.cwd()/"MainOnly.lean"])
    assert result==json.loads((Path(__file__).parent/"extent-room.json").read_text())
