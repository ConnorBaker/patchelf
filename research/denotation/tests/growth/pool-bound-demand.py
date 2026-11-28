"""A resident versioned dependency just outside DT_STRSZ and two original byte readers."""
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
suite = runpy.run_path(str(Path(__file__).with_name("pool-assignment.py")))
g, common, root = (suite[k] for k in ("gap", "common", "ROOT"))


def fixture(w):
    original = common["build"](w)
    size = len(common["roots"](original.read_bytes())[-1])
    base = g["gap"]["place"](original, bytes(271-size)+b"box", 932, w/"placed.so")
    raw = bytearray(base.read_bytes())
    fields, _, width, _, _, pool = common["roots"](raw)
    assert pool[271:] == b"box\0" and len(pool) == 275 and pool.count(b"box\0") == 1
    old, needed = next((n, p) for k, n, p in fields if k == 1)
    ps, ss = g["rows"](raw)
    dyn, d = next((i, s) for i, (_, s) in enumerate(ss) if s[1] == 6)
    _, load = next((at, p) for at, p in ps if p[0] == 1)
    assert load[2] == load[3] == 0 and load[5] == load[6] == 932+275
    assert ss[d[6]][1][4:6] == (932, 275)
    ver, = (s for _, s in ss if s[1] == 0x6ffffffe)
    owner = ver[4] + 4
    assert old == struct.unpack_from("<I",raw,owner)[0] == 15
    syms = next(s for _, s in ss if s[1] == 2)
    slots = [i+4 for i in range(syms[4],syms[4]+syms[5],syms[9]) if raw[i+4] == 4]
    va = d[3] + needed - d[4]
    struct.pack_into("<BBHQQ",raw,slots[0],1,0,dyn,va,1)
    struct.pack_into("<Q",raw,width,271)
    return raw, slots[1], needed, owner, width, va


def check(w, tool):
    raw, slot, needed, owner, width, va = fixture(w)
    env = common["ENV"] | {"LD_LIBRARY_PATH":str(w)}
    def run(src, name, *args, ok=True):
        out = w/name
        out.write_bytes(b"previous destination")
        result = subprocess.run([tool,*args,"--output",out,src],capture_output=True)
        assert (result.returncode == 0) == ok, (args, result.stderr)
        if not ok:
            assert out.read_bytes() == b"previous destination"
        return out
    def reads(file, provider, at, watched):
        # observe starts two fresh processes with RTLD_LAZY and RTLD_NOW.
        assert g["observe"](file,va,env)[1] == (provider,46,15)
        assert g["observe"](file,at,env)[1] == (provider,46,watched)
        name = b"libold.so" if provider == 31 else b"box"
        report = subprocess.check_output(["readelf","-VW",file])
        assert b"PACKAGE_1" in report and b"File: "+name+b" " in report
        assert subprocess.check_output([tool,"--print-needed",file]) == name+b"\n"
    rename = ("--replace-needed","libold.so","box")
    for at in (None,96,97):
        b = bytearray(raw)
        if at is not None:
            struct.pack_into("<BBHQQ",b,slot,1,0,0xfff1,at,1)
        observed = 96 if at is None else at
        src, alternative = w/"input.so", w/"bound.so"
        src.write_bytes(b)
        reads(src,31,observed,b[observed])
        public = run(src,"public.so",*rename,ok=at != 96)
        if at != 96:
            y = public.read_bytes()
            assert struct.unpack_from("<Q",y,width)[0] == 279
            assert struct.unpack_from("<Q",y,needed)[0] == 271
            reads(public,79,observed,187 if at is None else b[observed])
        u = bytearray(b)
        for offset, fmt, value in [(width,"<Q",275),(needed,"<Q",271),(owner,"<I",271)]:
            struct.pack_into(fmt,u,offset,value)
        assert [i for i,(x,y) in enumerate(zip(b,u)) if x!=y] == sorted([width,needed+1,owner+1])
        alternative.write_bytes(u)
        reads(alternative,79,observed,b[observed])
        back = run(alternative,"reverse.so","--replace-needed","box","libold.so")
        reads(back,31,observed,b[observed])
        changed = run(alternative,"set.so","--set-rpath","$ORIGIN",ok=at != 96)
        if at != 96:
            assert subprocess.check_output([tool,"--print-rpath",changed]) == b"$ORIGIN\n"
            reads(changed,79,observed,191 if at is None else b[observed])
        exposed = w/"exposed.so"
        x = bytearray(b)
        struct.pack_into("<Q",x,width,275)
        exposed.write_bytes(x)
        routed = run(exposed,"resident.so",*rename)
        y = routed.read_bytes()
        assert struct.unpack_from("<Q",y,needed)[0] == 271 and struct.unpack_from("<I",y,owner)[0] == 35
        reads(routed,79,observed,b[observed])
        if at == 96:
            # Distinguish exposing an existing spelling from overwriting a source spelling.
            for size in (271,275):
                struct.pack_into("<Q",x,width,size)
                x[932+271] = ord("f")
                exposed.write_bytes(x)
                reads(exposed,31,observed,b[observed])
                run(exposed,"missing.so",*rename,ok=False)
            assert g["observe"](exposed,932+271,env)[1] == (31,46,ord("f"))
            z = bytearray(u)
            z[932+271] = ord("f")
            alternative.write_bytes(z)
            assert b"fox: cannot open shared object file" in g["observe"](alternative,va,env)[0].stderr
        print("PHT subscriber",at,"source and successor controls verified",flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-pool-bound-") as temp:
        check(Path(temp), Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/"theory/.lake/build/bin/patchelf-theory")
