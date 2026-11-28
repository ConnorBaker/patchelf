"""A real glibc interpreter alias can occupy the GNU_STACK permission byte."""
import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory
import subprocess

ROOT = Path(__file__).resolve().parents[3]
GUEST = r"""
import ctypes as c, os
if "WITHDRAW_AFTER_START" in os.environ:
    os.unlink(os.environ["WITHDRAW_AFTER_START"])
ld = c.CDLL(None)
ld.dlopen.argtypes = [c.c_char_p, c.c_int]
ld.dlopen.restype = c.c_void_p
names = [bytes([6]), bytes([7]), os.fsencode(os.environ['EXPECTED_INTERPRETER'])]
print(''.join('1' if ld.dlopen(name, os.RTLD_NOLOAD|os.RTLD_NOW) else '0' for name in names),
      next(row.split()[1] for row in open('/proc/self/maps') if row.rstrip().endswith('[stack]')))
if os.environ.get("OBSERVE_PHDR"):
    ld.getauxval.argtypes=[c.c_ulong]
    ld.getauxval.restype=c.c_ulong
    print(hex(ld.getauxval(3)),ld.getauxval(5))
"""


@contextmanager
def memfile(data):
    fd = os.memfd_create("elf-stack-interpreter")
    try:
        os.write(fd,data)
        os.fchmod(fd,0o755)
        yield fd, f"/proc/self/fd/{fd}"
    finally:
        os.close(fd)


def run(binary, data, arguments, output=False):
    with memfile(data) as (fd,file), memfile(b"sentinel") as (dest,pathname):
        command = [binary,*arguments,*(["--output",pathname] if output else []),file]
        p = subprocess.run(command,pass_fds=(fd,dest),capture_output=True)
        return p,os.pread(dest, os.fstat(dest).st_size,0)


def check(binary, python, cpp=None):
    stock = python.read_bytes()
    assert stock[:6] == b"\x7fELF\x02\x01", "requires little-endian ELF64"
    first, = struct.unpack_from("<Q",stock,32)
    stride,count = struct.unpack_from("<HH",stock,54)
    entries = [(i,struct.unpack_from("<II6Q",stock,i)) for i in range(first,first+stride*count,stride)]
    (head,(_,_,off,original_va,_,size,*_)), = [r for r in entries if r[1][0]==3]
    (marker,row), = [r for r in entries if r[1][0]==0x6474e551]
    low = marker+4
    assert row[1]==6 and stock[low:low+2] == b"\x06\0"
    pathname = stock[off:off+size-1].decode()
    assert stock[off+size-1]==0 and pathname.startswith("/")
    mapping, = [p for _,p in entries if p[0]==1 and p[1]&4 and p[2]<=low and low+size<=p[2]+p[5]]
    va = mapping[3]+low-mapping[2]
    assert original_va != va
    src = bytearray(stock)
    struct.pack_into("<Q",src,head+16,va)
    def guest(data, expected=pathname, withdraw=None, phdr=False):
        env={k:v for k,v in os.environ.items() if k not in ("WITHDRAW_AFTER_START","OBSERVE_PHDR")}
        env.update(EXPECTED_INTERPRETER=str(expected),PYTHONHOME=str(python.resolve().parents[1]))
        if phdr: env["OBSERVE_PHDR"]="1"
        if withdraw is not None: env["WITHDRAW_AFTER_START"]=str(withdraw)
        with memfile(data) as (fd,file):
            p=subprocess.run([file,"-I","-B","-c",GUEST],pass_fds=(fd,),capture_output=True,
                             env=env)
            assert p.returncode==0,(p.returncode,p.stderr)
            return p.stdout.strip()
    assert guest(src)==b"100 rw-p"
    assert run(binary,src,["--print-interpreter"])[0].stdout==os.fsencode(pathname)+b"\n"
    p,stack=run(binary,src,["--set-execstack"],True)
    print("stack only",p.returncode,guest(stack) if not p.returncode else p.stderr.strip())
    if p.returncode: assert stack==b"sentinel"
    else: assert run(binary,stack,["--print-execstack"])[0].stdout==b"execstack: X\n"
    for args in [["--set-interpreter",pathname],["--set-interpreter",pathname,"--set-execstack"]]:
        p,data=run(binary,src,args,True)
        print(" ".join(args),p.returncode,p.stderr.strip())
        if p.returncode: assert data==b"sentinel"
        else: assert guest(data) == (b"001 rwxp" if "--set-execstack" in args else b"001 rw-p")
    joint=bytearray(src)
    struct.pack_into("<Q",joint,head+16,original_va)
    joint[low] |= 1
    assert guest(joint)==b"001 rwxp"
    assert run(binary,joint,["--print-interpreter"])[0].stdout==os.fsencode(pathname)+b"\n"
    assert run(binary,joint,["--print-execstack"])[0].stdout==b"execstack: X\n"
    print("source",hashlib.sha256(stock).hexdigest(),"mapped address",hex(va),
          "independent joint differences",[(i,a,b) for i,(a,b) in enumerate(zip(src,joint)) if a!=b])

    if cpp is None: return
    def upstream_set(args, wanted_stdout):
        result,file=run(cpp,src,args,True)
        assert result.returncode==0 and result.stdout==wanted_stdout,(result.stderr,result.stdout)
        return file
    shown=os.fsencode(pathname)+b"\n"
    same=upstream_set(["--set-interpreter",pathname],b"")
    assert same==src and guest(same)==b"100 rw-p"
    flags=bytearray(src)
    flags[low] |= 1
    for actions in [["--set-interpreter",pathname,"--set-execstack"],["--set-execstack","--set-interpreter",pathname]]:
        assert upstream_set(actions,b"")==upstream_set(["--print-interpreter",*actions],shown)==flags
    assert guest(flags)==b"010 rwxp"
    print("pinned displayed name",str(cpp),guest(same),guest(flags))

    # A private directory and an exclusive symlink give a different absolute name of identical byte width.
    with TemporaryDirectory(prefix="i",dir="/tmp") as temp:
        length=len(os.fsencode(pathname))-len(os.fsencode(temp))-1
        assert length>0
        alias=Path(temp)/("l"*length)
        loader=Path(pathname).resolve(strict=True)
        named=os.fsencode(alias)
        def launched(file, phdr=False):
            alias.symlink_to(loader)
            try:
                return guest(file,alias,alias,phdr)
            finally:
                alias.unlink(missing_ok=True)
        assert launched(src)==b"100 rw-p"  # The process removes the alternative before asking glibc.
        raw=bytearray(joint)
        raw[off:off+size]=named+b"\0"
        alone=["--set-interpreter",str(alias)]
        alone_out=upstream_set(alone,b"")
        direct_alone=bytearray(raw)
        direct_alone[low] &= ~1
        assert launched(alone_out)==launched(direct_alone)==b"001 rw-p"
        p,declined=run(binary,src,alone,True)
        if p.returncode: assert declined==b"sentinel"
        else: assert launched(declined)==b"001 rw-p"
        print("changed name alone",len(alone_out),"broader status",p.returncode)
        for actions in [["--set-interpreter",str(alias),"--set-execstack"],["--set-execstack","--set-interpreter",str(alias)]]:
            result,lean=run(binary,src,["--print-interpreter",*actions],True)
            assert result.stdout==shown,(result.stdout,result.stderr)
            if result.returncode: assert lean==b"sentinel"
            else: assert launched(lean)==b"001 rwxp"
            plain=upstream_set(actions,b"")
            printed=upstream_set(["--print-interpreter",*actions],shown)
            assert plain==printed
            if actions[0]=="--set-interpreter": cpp_changed=plain
            else: assert plain==cpp_changed
        for label,file in [("pinned changed name",cpp_changed),("joint changed name",raw)]:
            report=run(cpp,file,["--print-interpreter"])[0]
            assert report.returncode==0 and report.stdout==named+b"\n"
            start,=struct.unpack_from("<Q",file,32)
            step,number=struct.unpack_from("<HH",file,54)
            ph=next(i for i in range(start,start+step*number,step) if struct.unpack_from("<I",file,i)[0]==3)
            position,_,_,extent=struct.unpack_from("<4Q",file,ph+8)
            assert file[position:position+extent].split(b"\0",1)[0]==named
            live,auxv=launched(file,phdr=True).splitlines()
            print(label,len(file),"kernel offset",position,"alias and stack",live,"AT_PHDR / AT_PHNUM",auxv)
            assert live==b"001 rwxp"
            try:
                guest(file,alias)
                raise AssertionError("program launched with the requested interpreter withdrawn")
            except FileNotFoundError:
                pass
        assert guest(src,alias)==b"100 rw-p"


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool",type=Path,default=ROOT/"editor/.lake/build/bin/patchelf")
    parser.add_argument("--python",type=Path,default=Path("/usr/bin/python3.12"))
    upstream=parser.add_mutually_exclusive_group()
    upstream.add_argument("--upstream",type=Path)
    upstream.add_argument("--build-upstream",action="store_true")
    args=parser.parse_args()
    if args.build_upstream:
        sys.path.insert(0,str(ROOT/"theory/tests"))
        from needed_version import upstream as build
        with TemporaryDirectory(prefix="elf-interp-cpp-") as temp:
            os.nice(10)
            check(args.tool,args.python,build(Path(temp)))
    else:
        check(args.tool,args.python,args.upstream)
