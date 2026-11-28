"""Repeat the public mixed request and distinguish an actual header repair, a new mode and a cached input."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory


def check(trial,broad,work,src,wire,path):
    args = ["--set-interpreter",wire,"--set-execstack","--set-rpath",path]
    def run(data,stdout,request=args,ok=True):
        input_file, out = work/"input",work/"published"
        input_file.write_bytes(data)
        out.write_bytes(b"sentinel")
        proc=subprocess.run([trial,"--print-interpreter","--print-rpath",*request,"--output",out,input_file],
                            capture_output=True)
        assert proc.stdout == stdout and (proc.returncode == 0) == ok,(proc.returncode,proc.stderr,len(proc.stdout))
        result=out.read_bytes()
        if not ok: assert result == b"sentinel"
        return result
    def dyn(data):
        ph, = struct.unpack_from("<Q",data,32)
        pe,pn = struct.unpack_from("<HH",data,54)
        rows=[(i,struct.unpack_from("<II6Q",data,i)) for i in range(ph,ph+pe*pn,pe)]
        ip,p=next(x for x in rows if x[1][0]==3)
        d=next(p for _,p in rows if p[0]==2)
        return ip,p,[(i,struct.unpack_from("<QQ",data,i)) for i in range(d[2],d[2]+d[5],16)],d
    _,seg,_,_=dyn(src)
    original=src[seg[2]:].split(b"\0",1)[0]
    new=run(src,original+b"\n\n")
    current=wire+b"\n"+path+b"\n"
    assert run(new,current)==new
    assert run(new,current,["--set-rpath",path,"--set-interpreter",wire,"--set-execstack"])==new
    ip,_,cells,d=dyn(new)
    bad=bytearray(new)
    flags=next(i for i,(k,_) in cells if k==29)
    struct.pack_into("<Q",bad,flags,15)
    run(bad,current,ok=False)
    split=bytearray(new)
    cell=next(i for i,(k,_) in cells if k==10)
    struct.pack_into("<Q",split,ip+16,d[3]+cell+8-d[2])
    assert split!=new and run(split,current)==new
    out=work/"cache"
    (work/"input").write_bytes(new)
    subprocess.run([broad,"--build-resolution-cache","--output",out,work/"input"],check=True)
    cached=out.read_bytes()
    assert b".note.nixos.ldcache" in cached and run(cached,current)==cached
    return new


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trial",type=Path)
    parser.add_argument("broad",type=Path)
    parser.add_argument("--fixture",type=Path,help="directory with split, name and path from the earlier wire replay")
    parser.add_argument("--lean",type=Path,help="Lean in the patched theory environment for the original witness")
    args=parser.parse_args()
    here=Path(__file__).resolve().parent
    with TemporaryDirectory(prefix="elf-joint-role.") as d:
        work=Path(d)
        if args.fixture:
            root=args.fixture
        else:
            shared=runpy.run_path(str(here/"dynamic-interpreter-wire.py"))
            family=shared["shared"]
            (_,_,_),(_,marked,_)=family["sources"](work,work/"original-long-interpreter",work/"B")
            data=bytearray(marked.read_bytes())
            ip,_,_,_=shared["interp"](data)
            dyn=next(p for _,p in shared["rows"](data)[0] if p[0]==2)
            cell=next(i+8 for i in range(dyn[2],dyn[2]+dyn[5],16) if struct.unpack_from("<Q",data,i)[0]==10)
            name=data[cell:data.index(0,cell)]
            struct.pack_into("<QQ",data,ip+16,*([dyn[3]+cell-dyn[2]]*2))
            (work/"split").write_bytes(data)
            (work/"name").write_bytes(name)
            (work/"path").write_bytes(shared["package"].RUNPATH.encode())
            root=work
        files=[root/n for n in ("split","name","path")]
        check(args.trial.resolve(),args.broad.resolve(),work,*(p.read_bytes() for p in files))
        if args.lean:
            subprocess.run([args.lean,"-DwarningAsError=true","--run",here/"JointSourceCheck.lean",*files],check=True)
        print("original stdout, repeat both orders, changed registered pointer, refused mode and cached fixed point passed")

if __name__=="__main__": main()
