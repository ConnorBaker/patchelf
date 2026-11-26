"""Exercise dependency replacement across original and moved string-table storage."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import runpy
import struct
import subprocess
import sys

from needed_wire import ENV, OLD, THEORY, fixture, run, tags
from replacement_command import COMMAND, alias_case, path

READERS = runpy.run_path(str(THEORY.parent / "research/denotation/tests/growth/needed-prefix.py"))
FRESH = b"box"


def link(root, search, export):
    file = root / (export + ".so")
    code = ('extern int answer(void); int call(void){return answer();} int alias(void) __asm__("old.so");'
            f'int alias(void){{return 46;}} int {export}(void){{return 7;}}')
    run("cc", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=bfd", "-Wl,--build-id=none",
        "-Wl,--hash-style=" + ("both" if search else "gnu"), *(["-Wl,-rpath,$ORIGIN"] if search else []),
        "-x", "c", "-", "-L"+str(root), "-lold", "-o", file, input=code.encode())
    return file


def views(file):
    raw = file.read_bytes()
    ps, ss = READERS["rows"](raw)
    fields, _, _, _, start, pool = READERS["roots"](raw, ps, ss)
    assert READERS["symbol_strings"](raw)[1] == pool
    needed, = [v for tag,v,_ in fields if tag == 1]
    syms, = [s for _,s in ss if s[1] == 11]
    indices = [struct.unpack_from("<I",raw,i)[0] for i in range(syms[4],syms[4]+syms[5],syms[9])]
    alias, = [i for i in indices if READERS["spelling"](pool,i) == b"old.so"]
    following = min((s[4] for _,s in ss if s[4] >= start+len(pool) and s[5]),default=len(raw))
    return start, pool, needed, alias, following-start-len(pool)


def calls(file, extra, search, alias="old.so"):
    program = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.call(),getattr(d,sys.argv[3])(),getattr(d,sys.argv[2])())"
    env = ENV if search else dict(ENV, LD_LIBRARY_PATH=os.fsdecode(file.parent))
    return tuple(map(int,subprocess.check_output([sys.executable,"-c",program,file,extra,alias],env=env).split()))


def compact_checks(root):
    """Keep the suffix export and the original mapped pool, with and without RUNPATH."""
    tagged = alias_case(root, "old.so")
    pathless = root/"no-tag.so"
    READERS["without_runpath"](tagged, pathless)
    # Use the original ELF address independently of the current DT_STRTAB.
    reader = """import ctypes as c, sys
d = c.CDLL(sys.argv[1]); info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(d.call, c.c_void_p), c.byref(info))
print(d.call(), getattr(d, "old.so")(), c.string_at(info[1]+int(sys.argv[2]), int(sys.argv[3])).hex())
"""
    for source in [tagged,pathless]:
        original = source.read_bytes()
        _, pool, index, alias, spare = views(source)
        assert index + 3 == alias and 0 <= spare < len(FRESH)+1
        _, va = tags(source)
        env = ENV if source == tagged else dict(ENV,LD_LIBRARY_PATH=os.fsdecode(root))
        out = root/"compact-out.so"
        run("lake","env","lean","--run","tests/ExtentSource.lean","--moved",source,OLD,FRESH,cwd=THEORY)
        run(COMMAND,"--replace-needed",OLD,FRESH,"--output",out,source)
        assert source.read_bytes() == original and out.stat().st_size == len(original)
        comparison = THEORY.parent/"research/denotation/tests/growth/EnrolledPool.lean"
        run("lake","env","lean","--run",comparison,"--compare",source,out,OLD,FRESH,cwd=THEORY)
        _, fresh, chosen, _, _ = views(out)
        assert fresh.startswith(pool) and READERS["spelling"](fresh,chosen) == FRESH
        assert tags(out)[0] == [FRESH] and path(out) == path(source)
        for f,expected in [(source,31),(out,79)]:
            got = subprocess.check_output([sys.executable,"-c",reader,f,str(va),str(len(pool))],env=env).split()
            assert got == [str(expected).encode(),b"46",pool.hex().encode()]
        print("Compact package", source.name, "DT_STRTAB", va, "->", tags(out)[1])


def split(root, section_longer, invalid):
    """Alter the two extents independently and link the existing static symbols to .dynstr."""
    raw = bytearray(link(root,True,"x").read_bytes())
    ps, ss = READERS["rows"](raw)
    _, _, size, section, start, pool = READERS["roots"](raw,ps,ss)
    n = len(pool)
    raw[start+n:start+n+4] = b"box\0"
    struct.pack_into("<Q",raw,section+32 if section_longer else size,n+4)
    symrow, sym = next((row,s) for row,s in ss if s[1] == 2)
    names = ss[sym[6]][1]
    original = raw[names[4]:names[4]+names[5]]
    ordinal = next(i for i,(row,_) in enumerate(ss) if row == section)
    struct.pack_into("<I",raw,symrow+40,ordinal)
    for at in range(sym[4],sym[4]+sym[5],sym[9]):
        name = READERS["spelling"](original,struct.unpack_from("<I",raw,at)[0])
        idx = pool.find(name+bytes(1))
        if name == b"x" and (section_longer or invalid):
            idx = n
        struct.pack_into("<I",raw,at,max(0,idx))
    src = root/"split.so"
    src.write_bytes(raw)
    return src


def split_checks(root):
    (root/"x").write_bytes((root/"libnew.so").read_bytes())
    out = root/"split-out.so"
    for section_longer, invalid in [(True,False),(False,False),(False,True)]:
        src = split(root,section_longer,invalid)
        assert calls(src,"x",True) == (31,46,7)
        raw = src.read_bytes()
        run_pool = READERS["roots"](raw,*READERS["rows"](raw),equal_extents=False)[-1]
        section = READERS["symbol_strings"](raw)[1]
        assert (len(run_pool),len(section)) == ((33,37) if section_longer else (37,33))
        static = run("readelf","-sW",src).stdout.split(b"Symbol table '.symtab'")[1]
        assert (b" <corrupt>\n" in static) == invalid
        for name in ([b"x"] if invalid else [b"x",FRESH]):
            out.write_bytes(b"previous publication")
            proc = subprocess.run([COMMAND,"--replace-needed",OLD,name,"--output",out,src],env=ENV,capture_output=True)
            if invalid:
                assert proc.returncode == 1 and out.read_bytes() == b"previous publication"
            else:
                assert proc.returncode == 0 and calls(out,"x",True) == (79,46,7) and tags(out)[0] == [name]
                if name == FRESH:
                    changed = out.read_bytes()
                    runtime = READERS["roots"](changed,*READERS["rows"](changed),equal_extents=False)[-1]
                    linked = READERS["symbol_strings"](changed)[1]
                    prefix = max((run_pool,section),key=len)
                    assert runtime.startswith(prefix) and linked.startswith(prefix)
                fresh = out.read_bytes()
                observed = READERS["roots"](fresh,*READERS["rows"](fresh),equal_extents=False)
                assert observed[-1].startswith(run_pool) and READERS["symbol_strings"](fresh)[1].startswith(section)
                index, = [value for tag,value,_ in observed[0] if tag == 1]
                assert READERS["spelling"](observed[-1],index) == name
                # Interpret the static table through its *own* original link and bound.
                for file in (src,out):
                    listing = run("readelf","-sW",file).stdout.split(b"Symbol table '.symtab'")[1]
                    assert b" "+(FRESH if section_longer else b"x")+b"\n" in listing
            print("Altered bounds, longer", "section" if section_longer else "runtime",
                  "invalid static name" if invalid else "valid static name",name,proc.returncode)


def suffix_checks(root, baseline):
    """The two old names remain exports. Only the new names may share a suffix."""
    script = root/"suffix.ld"
    script.write_text("SECTIONS { .end (ADDR(.dynstr) + SIZEOF(.dynstr) + 16) : { BYTE(1); } } INSERT AFTER .dynstr;")
    source = root/"suffix.so"
    code = b"""extern int answer(void), middle(void);
int call(void) { return answer()+middle(); }
int a(void) __asm__("libold.so"); int a(void) { return 5; }
int b(void) __asm__("libmid.so"); int b(void) { return 6; }
"""
    run("cc","-nostdlib","-shared","-fPIC","-fuse-ld=bfd","-Wl,--build-id=none,--hash-style=both",
        "-Wl,-T,"+str(script),"-Wl,-rpath,$ORIGIN","-x","c","-","-L"+str(root),"-lold","-lmid","-o",source,input=code)
    for new, provider in [("libfoo.so","libnew.so"),("foo.so","libmid.so")]:
        (root/new).write_bytes((root/provider).read_bytes())
    raw = source.read_bytes()
    ps, ss = READERS["rows"](raw)
    _, _, _, _, start, old = READERS["roots"](raw,ps,ss)
    assert min(s[4] for _,s in ss if s[5] and s[4] >= start+len(old)) - start-len(old) == 16
    assert calls(source,"libmid.so",True,"libold.so") == (31,5,6)
    args = ["--replace-needed","libold.so","libfoo.so"], ["--replace-needed","libmid.so","foo.so"]
    outputs = []
    for first, second in (args,args[::-1]):
        out = root/"suffix-out.so"
        req = [*first,*second,"--output",out,source]
        if baseline:
            out.write_bytes(b"previous publication")
            assert subprocess.run([baseline,*req],env=ENV,capture_output=True).returncode == 1
            assert out.read_bytes() == b"previous publication"
        run(COMMAND,*req)
        result = out.read_bytes()
        fields, _, _, _, pos, pool = READERS["roots"](result,*READERS["rows"](result))
        assert pos == start and pool == old+b"libfoo.so\0"
        assert [i for tag,i,_ in fields if tag == 1] == [len(old),len(old)+3]
        assert calls(out,"libmid.so",True,"libold.so") == (79,5,6)
        outputs.append(result)
    assert outputs[0] == outputs[1] and source.read_bytes() == raw


def check(work, baseline=None):
    root, *_ = fixture(work,"A")
    (root/"box").write_bytes((root/"libnew.so").read_bytes())
    for search, export in [(True,"x"),(False,"xyz")]:
        source = link(root,search,export)
        original = source.read_bytes()
        start, pool, dep, alias, spare = views(source)
        assert alias == dep+3 and FRESH+bytes(1) not in pool and spare >= len(FRESH)+1
        assert calls(source,export,search) == (31,46,7)
        run("lake","env","lean","--run","tests/ExtentSource.lean",source,OLD,FRESH,cwd=THEORY)
        out = root/"out.so"
        req = ["--replace-needed",OLD,FRESH,"--output",out,source]
        if baseline:
            out.write_bytes(b"previous publication")
            assert subprocess.run([baseline,*req],env=ENV,capture_output=True).returncode == 1
            assert out.read_bytes() == b"previous publication"
        run(COMMAND,*req)
        assert source.read_bytes() == original and len(original) == out.stat().st_size
        new_start, new, index, same_alias, _ = views(out)
        assert (new_start,same_alias) == (start,alias) and len(pool) < len(new) <= len(pool)+spare
        assert READERS["spelling"](new,index) == FRESH
        assert all(READERS["spelling"](new,i) == READERS["spelling"](pool,i) for i in range(len(pool)))
        assert path(out) == path(source) == ([b"$ORIGIN"] if search else []) and tags(out)[0] == [FRESH]
        assert calls(out,export,search) == (79,46,7)
        longer = b"carton"
        (root/"carton").write_bytes((root/"libnew.so").read_bytes())
        run(COMMAND,"--replace-needed",OLD,longer,"--output",out,source)
        assert calls(out,export,search) == (79,46,7) and tags(out)[0] == [longer]
        print(f"{export}: pool at {start}, {len(pool)}->{len(new)}, file {len(original)}, slack {spare}")

    compact_checks(root)
    split_checks(root)
    suffix_checks(root,baseline)
    source = link(root,True,"x")
    out = root/"runpath.so"
    run("lake","env","lean","--run","tests/Needed.lean","--grow-runpath",source,out,"lib",cwd=THEORY)
    assert tags(out) == tags(source) and path(source) == [b"$ORIGIN"] and path(out) == [b"lib"]
    assert out.stat().st_size == source.stat().st_size
    program = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.call(),getattr(d,'old.so')(),d.x())"
    directory = root/"lib"
    directory.mkdir()
    (root/"libold.so").rename(directory/"libold.so")
    missing = subprocess.run([sys.executable,"-c",program,source],env=ENV,cwd=root,capture_output=True)
    assert missing.returncode and OLD in missing.stderr
    assert run(sys.executable,"-c",program,out,cwd=root).stdout.strip() == b"31 46 7"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, help="fixed-routing command predating table growth")
    parser.add_argument("old_binary", nargs="?", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.baseline and args.old_binary:
        parser.error("supply one baseline executable")
    with TemporaryDirectory() as tmp:
        check(Path(tmp),args.baseline or args.old_binary)
