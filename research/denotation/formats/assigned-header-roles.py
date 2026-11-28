"""Test the ordinary same-width path assignment, its independent subscriber, and the next tag operation."""
import argparse
import importlib.util
import os
from contextlib import ExitStack
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

source = Path(__file__).with_name("resident-header-roles.py")
spec = importlib.util.spec_from_file_location("resident",source)
resident = importlib.util.module_from_spec(spec)
spec.loader.exec_module(resident)
joint = resident.joint


def check(binary, selected, python, lean):
    resident.check(binary, python, None, None)
    src = bytearray(python.read_bytes())
    ph, sh = struct.unpack_from("<QQ", src, 32)
    pe, pn, se, sn, ni = struct.unpack_from("<HHHHH", src, 54)
    rows = [(r,struct.unpack_from("<II6Q",src,r)) for r in range(ph,ph+pe*pn,pe)]
    (ip,(_,_,off,nominal,_,size,_,_)), = [r for r in rows if r[1][0] == 3]
    (marker,_), = [r for r in rows if r[1][0] == 0x6474e551]
    low = marker+4
    load, = [p for _,p in rows if p[0] == 1 and p[1]&4 and p[2] <= low < p[2]+p[5]]
    struct.pack_into("<Q",src,ip+16,load[3]+low-load[2])
    original = bytes(src[off:off+size-1])
    sections = [struct.unpack_from("<IIQQQQIIQQ",src,sh+se*i) for i in range(sn)]
    strings = sections[ni][4]
    observer, = [sh+se*i for i,s in enumerate(sections) if
                 src[strings+s[0]:].split(b"\0",1)[0] == b".gnu_debuglink"]

    with TemporaryDirectory(prefix="i",dir="/tmp") as d:
        dest = Path(d)/("l"*(len(original)-len(os.fsencode(d))-1))
        wanted = os.fsencode(dest)
        assert len(wanted) == len(original) and original[0] == wanted[0] and original[1] != wanted[1]
        def guest(data, flags):
            dest.symlink_to(Path(os.fsdecode(original)).resolve(strict=True))
            try:
                with joint.memfile(data) as (fd,file):
                    env = os.environ | {"EXPECTED_INTERPRETER":str(dest),"WITHDRAW_AFTER_START":str(dest),
                                        "PYTHONHOME":str(python.resolve().parents[1])}
                    assert subprocess.run([file,"-I","-B","-c",joint.GUEST],pass_fds=(fd,),env=env,
                        check=True,capture_output=True).stdout.strip() == b"001 "+flags
                    assert not dest.exists()
                    try: subprocess.run([file,"-V"],pass_fds=(fd,),capture_output=True)
                    except FileNotFoundError: pass
                    else: raise AssertionError("kernel accepted a withdrawn interpreter")
            finally:
                dest.unlink(missing_ok=True)
        change = ["--set-interpreter", wanted]
        stack = ["--set-execstack"]
        for args, flag in [(change,0),(change+stack,1),(stack+change,1)]:
            expected = bytearray(src)
            struct.pack_into("<Q",expected,ip+16,nominal)
            expected[off:off+size] = wanted+b"\0"
            expected[low] = 6+flag
            p, changed = joint.run(binary,src,["--print-interpreter",*args],True)
            assert p.returncode == 0 and changed == expected and p.stdout == original+b"\n",(args,p.stderr)
            guest(changed,b"rwxp" if flag else b"rw-p")
            for tool, data, request in [(binary,changed,args), (binary,src,args+["--add-debug-tag"]),
                                        (selected,changed,["--add-debug-tag"])]:
                p, repeat = joint.run(tool,data,request,True)
                assert not p.returncode and repeat == changed, (request,p.stderr)
            p, b = joint.run(binary,src,args+["--replace-needed","nonexistent","different"],True)
            assert p.returncode and b == b"sentinel"
        sources = [src]
        for i in (0,1):
            held = bytearray(src)
            struct.pack_into("<QQ",held,observer+24,off+i,1)
            sources.append(held)
            p, b = joint.run(binary,held,change+stack,True)
            if i == 1:
                assert p.returncode and b == b"sentinel"
            else:
                assert not p.returncode and b[off] == held[off]
                guest(b,b"rwxp")
        if lean:
            with ExitStack() as contexts:
                files = [contexts.enter_context(joint.memfile(b)) for b in sources]
                fds, paths = zip(*files)
                subprocess.run([lean, "--run", Path(__file__).with_name("AssignedHeaderSource.lean"),
                                dest,*paths],pass_fds=fds,check=True)
    print("changed pathname, runtime lookup after withdrawal, held changed/unchanged byte, "
          "both orders, repeated requests, identity DEBUG and remaining mixed refusal passed")


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary",type=Path)
    parser.add_argument("selected",type=Path)
    parser.add_argument("--python",type=Path,default=Path("/usr/bin/python3.12"))
    parser.add_argument("--lean",type=Path,help="Lean from the patched build environment for the source check")
    args=parser.parse_args()
    check(args.binary.resolve(),args.selected.resolve(),args.python,args.lean)
