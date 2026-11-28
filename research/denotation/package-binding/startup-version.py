"""A GNU AArch64 relocation writes a version word before the corresponding PLT call."""
import ctypes as c
import os
from pathlib import Path
import runpy
import struct
import subprocess as sp
import sys
import tempfile

CASE = runpy.run_path(str(Path(__file__).with_name("version-index.py")))
ROOT, ROW, NOMINAL = 0x1fe8c, CASE["ROW"], CASE["NOMINAL"]


def guest(file,mode,old,new):
    lib = c.CDLL(file,mode=mode)
    lm = c.POINTER(c.c_size_t)()
    info = c.CDLL(None).dlinfo
    info.argtypes = [c.c_void_p,c.c_int,c.c_void_p]
    assert info(lib._handle,2,c.byref(lm))==0
    base = lm[0]
    word = lambda addr: c.c_uint16.from_address(base+addr+2).value
    print(word(old),word(new),lib.second_need(),lib.answer())


def source(seed, hit):
    b = bytearray(seed)
    u,put = CASE["get"],CASE["put"]
    for o in (32,40):
        put(b,64+o,0x478)  # back the new RELA at 0x460
        put(b,120+o,u(b,120+o)+16)
    for o in (8,16,24):
        put(b,120+o,u(b,120+o)-16)
    dest = ROOT - (4 if hit else 12)
    struct.pack_into("<QQq",b,0x460,dest,257,4<<48)
    for i,(k,v) in enumerate([(7,0x460),(8,24),(9,24),(0,0)]):
        struct.pack_into("<QQ",b,ROW+16*(15+i),k,v)
    return b


def gained(seed):
    """Move the equal named array into writable storage hit by the preexisting ABS64."""
    b = source(seed,False)
    u,put = CASE["get"],CASE["put"]
    pos = 0xfe7c
    va = pos+0x10000
    b[pos:pos+10] = b[ROOT-0x10000:ROOT-0x10000+10]
    sec = u(b,40)+6*64  # .gnu.version
    assert u(b,sec+16)==NOMINAL
    put(b,sec+16,va)
    put(b,sec+24,pos)
    put(b,0x460,va-4)
    for field in (8,16,24):
        put(b,120+field,u(b,120+field)-4)
    for field in (32,40):
        put(b,120+field,u(b,120+field)+4)
    return b


def separate(src):
    b = bytearray(src)
    u,put = CASE["get"],CASE["put"]
    pos = 0xfca0
    assert not any(b[pos:pos+336])
    b[pos:pos+336] = b[ROW:ROW+336]
    for i in [1,2,6]:  # LOAD, DYNAMIC, GNU_RELRO
        h = 64+56*i
        delta = u(b,h+8)-pos
        for o in [8,16,24]: put(b,h+o,u(b,h+o)-delta)
        if i!=2:
            for o in [32,40]: put(b,h+o,u(b,h+o)+delta)
    sh = u(b,40)
    va = 0x10000+pos
    put(b,sh+13*64+16,va)
    put(b,sh+13*64+24,pos)
    for i in [13,21]:  # .dynamic section symbol, _DYNAMIC
        field = u(b,sh+17*64+24)+24*i+8
        assert u(b,field)==0x1fe90
        put(b,field,va)
    assert u(b,0xffe0)==0x1fe90
    put(b,0xffe0,va)  # GOT[0]
    return b


def check(work, tool, historical):
    seed,_ = CASE["prepare"](work)
    for name,hit in [("overlap",True),("neighbor",False),("separate",True),("gained",False)]:
        src = work/name
        raw = source(seed,hit)
        src.write_bytes(separate(raw) if name=="separate" else gained(seed) if name=="gained" else raw)
        def observe(file, expected):
            b = file.read_bytes()
            table = CASE["get"](b,64+2*56+8)
            assert CASE["get"](b,table+14*16)==0x6ffffff0
            ptr = CASE["get"](b,table+14*16+8)
            for mode in (os.RTLD_LAZY,os.RTLD_NOW):
                r = sp.check_output([sys.executable,"-B",__file__,"guest",file,str(mode),str(ROOT),str(ptr)],text=True,
                                    env={k:v for k,v in os.environ.items() if not k.startswith("LD_")})
                assert tuple(map(int,r.split()))==expected,(name,mode,r,expected)
            return ptr
        old = 4 if hit else 15
        before = (old,old,99 if hit else 61,35)
        assert observe(src,before)==ROOT
        dump = sp.check_output(["readelf","-rDW",src],text=True)
        assert "R_AARCH64_ABS64" in dump and "4000000000000" in dump
        out = work/(name+".out")
        q=sp.run([tool,"--print-rpath","--set-rpath","$ORIGIN/new","--output",out,src],capture_output=True)
        assert q.stdout==b"$ORIGIN/old\n",q
        if q.returncode:
            assert not historical and name in ("overlap","gained") and not out.exists(),q
            print(name,"refused"); continue
        assert sp.check_output([tool,"--print-rpath",out])==b"$ORIGIN/new\n"
        expected=before
        if historical and name=="overlap": expected=(4,15,61,35)
        if historical and name=="gained": expected=(15,4,99,35)
        ptr=observe(out,expected)
        if historical: assert ptr=={"separate":ROOT, "gained":0x1fe7c}.get(name,NOMINAL)
        print(name,hex(ptr),expected)


if __name__=="__main__":
    if sys.argv[1]=="guest":
        guest(sys.argv[2],*map(int,sys.argv[3:]))
    else:
        with tempfile.TemporaryDirectory(prefix="elf-startup-version-") as d:
            check(Path(d),Path(sys.argv[1]).resolve(),"--historical" in sys.argv[2:])
