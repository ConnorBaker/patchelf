"""A real glibc interpreter alias can occupy the GNU_STACK permission byte."""
import argparse
from contextlib import contextmanager
import hashlib
import os
from pathlib import Path
import struct
import subprocess

ROOT = Path(__file__).resolve().parents[3]
GUEST = r"""
import ctypes as c, os
ld = c.CDLL(None)
ld.dlopen.argtypes = [c.c_char_p, c.c_int]
ld.dlopen.restype = c.c_void_p
names = [bytes([6]), bytes([7]), os.fsencode(os.environ['EXPECTED_INTERPRETER'])]
print(''.join('1' if ld.dlopen(name, os.RTLD_NOLOAD|os.RTLD_NOW) else '0' for name in names),
      next(row.split()[1] for row in open('/proc/self/maps') if row.rstrip().endswith('[stack]')))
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


def check(binary, python):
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
    def guest(data):
        with memfile(data) as (fd,file):
            p=subprocess.run([file,"-I","-B","-c",GUEST],pass_fds=(fd,),capture_output=True,
                             env=os.environ|{"EXPECTED_INTERPRETER":pathname,"PYTHONHOME":str(python.resolve().parents[1])})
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


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool",type=Path,default=ROOT/"editor/.lake/build/bin/patchelf")
    parser.add_argument("--python",type=Path,default=Path("/usr/bin/python3.12"))
    args=parser.parse_args()
    check(args.tool,args.python)
