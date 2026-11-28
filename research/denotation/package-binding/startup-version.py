"""A GNU AArch64 relocation writes a version word before the corresponding PLT call."""
import argparse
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


def guest(file,mode,*coordinates):
    lib = c.CDLL(file,mode=mode)
    if not coordinates:
        print(lib.second_need(),lib.answer())
        return
    old,new = coordinates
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


def exchange_labels(src):
    """Solve the fixed-address alternative on this dual-import requester."""
    get, put = CASE["get"], CASE["put"]
    tags = {get(src, p): get(src, p+8) for p in range(ROW, ROW+15*16, 16)}
    assert tags[0x6ffffff0] == ROOT
    section = get(src, 40) + 6*64
    declared, size = get(src, section+24), get(src, section+32)
    assert size == 10
    other = tags[0x6ffffffe] + 22
    positions = {other, other+16}
    for start in (declared, ROOT-0x10000):
        positions.update(range(start, start+size, 2))
    out = bytearray(src)
    for pos in positions:
        word = get(src, pos, 2)
        low = word & 0x7fff
        put(out, pos, (word & 0x8000) | {15:29, 29:15}.get(low, low), 2)
    path = tags[5] + tags[15]
    assert src[path:path+12] == b"$ORIGIN/old\0" and get(out, ROW) == 29
    out[path:path+12] = b"$ORIGIN/new\0"
    return out


def check(work, tool, historical, follow=None, require_candidate=False):
    seed,_ = CASE["prepare"](work)
    for name,hit in [("overlap",True),("neighbor",False),("separate",True),("gained",False),("writes15",True)]:
        src = work/name
        raw = source(seed,hit)
        if name == "writes15":
            struct.pack_into("<q",raw,0x460+16,15<<48)
        elif name == "separate":
            raw = separate(raw)
        elif name == "gained":
            raw = gained(seed)
        src.write_bytes(raw)
        def observe(file,inspect_words=True):
            # The archived layouts offer additional diagnostic readings at two known VAs.
            ptr, coordinates = None, []
            if inspect_words:
                b = file.read_bytes()
                table = CASE["get"](b,64+2*56+8)
                assert CASE["get"](b,table+14*16)==0x6ffffff0
                ptr = CASE["get"](b,table+14*16+8)
                coordinates = [str(ROOT),str(ptr)]
            readings = []
            for mode in (os.RTLD_LAZY,os.RTLD_NOW):
                r = sp.check_output([sys.executable,"-B",__file__,"guest",file,str(mode),*coordinates],text=True,
                                    env={k:v for k,v in os.environ.items() if not k.startswith("LD_")})
                readings.append(tuple(map(int,r.split())))
            assert readings[0] == readings[1], (name,readings)
            return ptr,readings[0]
        old = 4 if hit and name != "writes15" else 15
        before = (old,old,99 if old == 4 else 61,35)
        assert observe(src) == (ROOT,before)
        if name != "separate":
            changed = work/(name+".exchange")
            changed.write_bytes(exchange_labels(raw))
            assert sp.check_output([tool,"--print-rpath",changed]) == b"$ORIGIN/new\n"
            key = old if hit else 29
            expected_call = 99 if name == "writes15" else before[2]
            assert observe(changed) == (ROOT,(key,key,expected_call,35))
            if expected_call == before[2]:
                CASE["moved_dependency"](follow,changed,ROOT+2,(35,before[2],key))
        dump = sp.check_output(["readelf","-rDW",src],text=True)
        assert "R_AARCH64_ABS64" in dump and f"{(15 if name == 'writes15' else 4)<<48:x}" in dump
        out = work/(name+".out")
        q=sp.run([tool,"--print-rpath","--set-rpath","$ORIGIN/new","--output",out,src],capture_output=True)
        assert q.stdout==b"$ORIGIN/old\n",q
        if q.returncode:
            assert not historical and not require_candidate and name in ("overlap","gained") and not out.exists(),q
            print(name,"refused"); continue
        assert sp.check_output([tool,"--print-rpath",out])==b"$ORIGIN/new\n"
        expected=before
        if historical and name=="overlap": expected=(4,15,61,35)
        if historical and name=="gained": expected=(15,4,99,35)
        ptr,actual = observe(out,inspect_words=historical)
        assert actual[-2:] == expected[-2:], (name,actual,expected)
        if historical:
            assert actual == expected and ptr == {"separate":ROOT, "gained":0x1fe7c}.get(name,NOMINAL)
        if actual[-2:] == before[-2:]:
            CASE["moved_dependency"](follow,out,None,(before[-1],before[-2]))
        print(name,hex(ptr) if ptr is not None else "calls",actual)

    if require_candidate:
        # STT_OBJECT records a pre-relocation byte independently of the ABS64 destination.
        for delta in [0, 1]:
            raw = source(seed, True)
            addr = ROOT + 2 + delta
            symtab = CASE["get"](raw, CASE["get"](raw, 40) + 17*64 + 24)
            struct.pack_into("<BBHQQ", raw, symtab + 17*24+4, 1, 0, 0xfff1, addr, 1)
            src, out = work/f"held-{delta}", work/f"held-{delta}.out"
            src.write_bytes(raw)
            expected = (35, 99, 0 if delta else 4)
            assert CASE["calls"](src, addr) == [expected]*2
            for flags in [[], ["--print-rpath"]]:
                out.write_bytes(b"CANARY")
                r = sp.run([tool, *flags, "--set-rpath", "$ORIGIN/new", "--output", out, src], capture_output=True)
                assert r.stdout == (b"$ORIGIN/old\n" if flags else b"")
                if r.returncode:
                    assert delta == 0 and out.read_bytes() == b"CANARY"
                else:
                    assert out.read_bytes()[addr-0x10000] == raw[addr-0x10000]
                    assert sp.check_output([tool, "--print-rpath", out]) == b"$ORIGIN/new\n"
                    assert CASE["calls"](out, addr) == [expected]*2
            if out.read_bytes() != b"CANARY":
                CASE["moved_dependency"](follow, out, addr, expected)
            print(src.name, "declined" if r.returncode else "published", "initial byte", raw[addr-0x10000])


if __name__=="__main__":
    if sys.argv[1:2]==["guest"]:
        guest(sys.argv[2],*map(int,sys.argv[3:]))
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("editor",type=Path)
        parser.add_argument("--historical",action="store_true")
        parser.add_argument("--require-candidate",action="store_true",help="require a successful edit on each working source")
        parser.add_argument("--follow-up",type=Path,help="editor for the subsequent moved dependency")
        args = parser.parse_args()
        with tempfile.TemporaryDirectory(prefix="elf-startup-version-") as d:
            check(Path(d),args.editor.resolve(),args.historical,args.follow_up.resolve() if args.follow_up else None,args.require_candidate)
