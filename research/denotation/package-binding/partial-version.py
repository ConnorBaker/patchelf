"""Test the last byte of backing for a ten-byte VERSYM with two file-backed imported words."""
import ctypes as c
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CASE = runpy.run_path(str(HERE / "version-index.py"))


def guest(file, mode, pointer):
    h = c.CDLL(file,mode=mode)
    # Both calls use known compiler entry values; neither searches the final exported VERSYM.
    link = c.POINTER(c.c_size_t)()
    info = c.CDLL(None).dlinfo
    info.argtypes = [c.c_void_p, c.c_int, c.c_void_p]
    assert info(h._handle,2,c.byref(link))==0
    base = link[0]
    print(*struct.unpack("<5H",c.string_at(base+pointer,10)),flush=True)
    for entry in [0x3c4,0x3b0]:  # second_need → anchor, answer → api
        print(c.CFUNCTYPE(c.c_int)(base+entry)(),flush=True)


def check(w, editor, historical, require_candidate):
    src, tags = CASE["prepare"](w)
    assert src[CASE["ROW"]-4:CASE["ROW"]+6] == struct.pack("<5H",0,15,15,0,0)
    slot = 64+4*56
    assert struct.unpack_from("<I",src,slot)[0]==0x6474e550
    srcfile,out = w/"original", w/"out"
    for n in [9,10]:
        data = bytearray(src)
        struct.pack_into("<II6Q",data,slot,1,6,0xfe8c,0x3fe8c,0x3fe8c,n,16,65536)
        struct.pack_into("<Q",data,tags[0x6ffffff0]+8,0x3fe8c)
        srcfile.write_bytes(data)
        def process(file, good):
            raw = file.read_bytes()
            ptr = struct.unpack_from("<Q",raw,tags[0x6ffffff0]+8)[0]
            syms = sp.run(["readelf","--dyn-syms","-W",file],capture_output=True,text=True,check=True).stdout
            assert all(any(f"{va:016x}" in l and l.split()[-1]==name for l in syms.splitlines()) for va,name in
                       [(0x3c4,"second_need"),(0x3b0,"answer")])
            for mode in (os.RTLD_LAZY,os.RTLD_NOW):
                p = sp.run([sys.executable,"-B",__file__,"guest",file,str(mode),str(ptr)],capture_output=True,text=True,errors="replace",
                           env={k:v for k,v in os.environ.items() if not k.startswith("LD_")})
                if good:
                    assert p.returncode==0 and p.stdout.splitlines()==["0 15 15 0 0","61","35"],p
                else:
                    assert p.returncode!=0,p
                    if mode==os.RTLD_LAZY:
                        assert p.stdout.splitlines()[:2]==["0 15 29 0 0","61"],p
            return ptr
        assert process(srcfile,True)==0x3fe8c
        if n==9:
            staged = bytearray(data)
            struct.pack_into("<Q",staged,tags[0x6ffffff0]+8,CASE["NOMINAL"])
            pre, repaired = w/"prebound", w/"prebound-out"
            pre.write_bytes(staged)
            assert process(pre,True)==CASE["NOMINAL"]
            sp.run([editor,"--set-rpath","$ORIGIN/new","--output",repaired,pre],check=True)
            assert process(repaired,True)==CASE["NOMINAL"]
        out.unlink(missing_ok=True)
        q = sp.run([editor,"--print-rpath","--set-rpath","$ORIGIN/new","--output",out,srcfile],capture_output=True)
        assert q.stdout==b"$ORIGIN/old\n",q
        bare = w/"bare"
        bare.unlink(missing_ok=True)
        plain = sp.run([editor,"--set-rpath","$ORIGIN/new","--output",bare,srcfile], capture_output=True)
        assert plain.returncode == q.returncode and not plain.stdout, plain
        if q.returncode:
            assert n==9 and not historical and not require_candidate and not out.exists() and not bare.exists(),q
            print(n,"refused"); continue
        assert bare.read_bytes() == out.read_bytes()
        assert sp.check_output([editor,"--print-rpath",out])==b"$ORIGIN/new\n"
        elected = process(out,not (n==9 and historical))
        if historical:
            assert elected==(0x3fe8c if n==9 else CASE["NOMINAL"])
        print(n,hex(elected),"broken" if n==9 and historical else "preserved")


if __name__=="__main__":
    if sys.argv[1]=="guest":
        guest(sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
    else:
        with tempfile.TemporaryDirectory(prefix="elf-partial-version-") as work:
            check(Path(work),Path(sys.argv[1]).resolve(),"--historical" in sys.argv[2:],"--require-candidate" in sys.argv[2:])
