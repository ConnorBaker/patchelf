"""Exercise the ordinary AArch64 SONAME route and the same named Linux/DSO byte."""
import argparse
import ctypes
import json
import os
from pathlib import Path
import platform
import runpy
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
common=runpy.run_path(str(HERE.parent/"typed"/"replay.py"))
run,digest=common["run"],common["digest"]
SHAS={"old":"399cf648cddfae5bc766241c4f680c25f5f1d3d39f33af5f621c94f3f891a5b6",
      "candidate":"2c06f848fd7d1d265eee0a40aa4ce70f90815f2d4ca44a3f12550a327725190b",
      "upstream":"48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"}


def experiment(d,editors,sdk=None,lib=None):
    assert platform.machine()=="aarch64" and os.sysconf("SC_PAGE_SIZE")==4096
    for key,p in editors.items():
        if p.suffix==".zst":
            out=d/key
            run("zstd","-qd","-o",out,p)
            out.chmod(0o700)
            editors[key]=out
        assert digest(editors[key])==SHAS[key]
    obj=d/"sample.o"
    src=d/"source"
    run("as","-o",obj,HERE.parent/"probe.s")
    run("ld","-shared","-Bsymbolic","-z","max-page-size=4096","--build-id=none","--hash-style=both",
        "-soname","libsample.so","--disable-new-dtags","-rpath","/original/long","--strip-all",
        "-T",HERE.parent/"typed"/"dynamic.ld","-o",src,obj)
    src.write_bytes(src.read_bytes().ljust(2048,b"\0")+bytes([53]))
    assert digest(src)=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    def observed(f):
        return (subprocess.run([f]).returncode,int(run(sys.executable,"-c",
            'import ctypes,sys; print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',f)))
    assert observed(src)==(53,0)
    data={}
    for name in ["libsample.so","x","sampled","libwith-a-long-new-provider-name.so"]:
        cases={}
        for key,editor in editors.items():
            out=d/(key+"-"+name)
            run(editor,"--set-soname",name,"--output",out,src)
            assert run(editor,"--print-soname",out)==name
            run(editors["candidate"],"validate",out)
            main,opened=observed(out)
            assert (main,opened)==((53,0) if key=="upstream" or name=="libsample.so" else (0,0))
            if name=="libsample.so":
                assert out.read_bytes()==src.read_bytes()
            cases[key]=dict(file=digest(out),bytes=out.stat().st_size,linuxMain=main,glibcOpened=opened)
            if sdk and key!="old" and name in ("libsample.so","libwith-a-long-new-provider-name.so"):
                log=run(sdk/"lean","--run",HERE/"Check.lean",src,name,out,env=dict(os.environ,LEAN_PATH=str(lib)))
                own=(key=="candidate" or name=="libsample.so")
                accepted=(main==53)
                expected=[f"class=false ordinary={str(own).lower()} publication={str(own).lower()} proposed=true",
                          f"main={main} opened={opened}","retained" if accepted else "initial object data changed"]
                assert log.splitlines()==expected,(name,key,log)
        assert cases["old"]==cases["candidate"]
        data[name]=cases
    assert digest(src)=="0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0"
    v=ctypes.CDLL(None).gnu_get_libc_version
    v.restype=ctypes.c_char_p
    return dict(product="3e473afcfd361dc43eea17ae489b2db0a63924bc",editors=SHAS,source=digest(src),
                kernel=platform.release(),glibc=v().decode(),pagesize=4096,cases=data)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    for k in SHAS:p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--sdk",type=Path)
    p.add_argument("--lib",type=Path)
    args=p.parse_args()
    if bool(args.sdk)!=bool(args.lib):p.error("--sdk and --lib must be supplied together")
    with tempfile.TemporaryDirectory(prefix="soname-phase-replay-") as tmp:
        print(json.dumps(experiment(Path(tmp),{k:getattr(args,k).resolve() for k in SHAS},
                                    args.sdk,args.lib),indent=2))
