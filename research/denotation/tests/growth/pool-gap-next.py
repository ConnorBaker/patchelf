"""Replay a versioned replacement after first RUNPATH on AArch64, including an original page alias."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import runpy
import struct
import subprocess
import sys

gap = runpy.run_path(str(Path(__file__).with_name("pool-gap.py")))
common, rows = gap["common"], gap["rows"]
rename = ["--replace-needed", "libold.so", "box"]
path = (b"$ORIGIN:" + b"a:"*4335)[:4335]


def observe(file, va, env=None):
    child = """import ctypes as c, os, sys
ld = c.CDLL(None)
ld.dlopen.argtypes = [c.c_char_p, c.c_int]
ld.dlopen.restype = c.c_void_p
ld.dlerror.restype = c.c_char_p
handle = ld.dlopen(os.fsencode(sys.argv[1]), getattr(os, sys.argv[3]))
if not handle:
    sys.exit(os.fsdecode(ld.dlerror()))
d = c.CDLL(None, handle=handle)
a = (c.c_void_p * 4)()
assert ld.dladdr(c.cast(d.call,c.c_void_p), c.byref(a)) and d.x() == 7
print(d.call(),getattr(d,"old.so")(),c.string_at(a[1]+int(sys.argv[2]),1)[0])"""
    def load(binding):
        return subprocess.run([sys.executable,"-c",child,file,str(va),binding],
                              env=common["ENV"] if env is None else env,capture_output=True)
    lazy, eager = load("RTLD_LAZY"), load("RTLD_NOW")
    assert (lazy.returncode,lazy.stdout,lazy.stderr) == (eager.returncode,eager.stdout,eager.stderr)
    return lazy, tuple(map(int,lazy.stdout.split()))


def object_at(raw, va):
    syms, = [s for _,s in rows(raw)[1] if s[1] == 2]
    at = syms[4]+16*syms[9]+4
    assert raw[at] == 4
    struct.pack_into("<BBHQQ",raw,at,1,0,0xfff1,va,1)


def header_section(source, target, byte):
    """Give a section reader one byte of the first LOAD's p_filesz."""
    raw = bytearray(source.read_bytes())
    ps, ss = rows(raw)
    load = next(at for at, ph in ps if ph[0] == 1)
    pos = load + 32 + byte
    names = ss[struct.unpack_from("<H", raw, 62)[0]][1][4]
    site, original = next((at, s) for at, s in ss if raw.startswith(b".comment\0", names+s[0]))
    assert all(s[1] in (0, 8) or not s[4] <= pos < s[4]+s[5] for _, s in ss)
    raw[names+original[0]:names+original[0]+8] = b".watched"
    struct.pack_into("<Q", raw, site+8, 0)
    struct.pack_into("<QQ", raw, site+24, pos, 1)
    struct.pack_into("<Q", raw, site+56, 0)
    target.write_bytes(raw)
    return pos


def header_subscribers(tool, original):
    for byte in (0, 2):
        src = original.parent/f"header-{byte}.so"
        pos = header_section(original, src, byte)
        dump = ["readelf", "-x", ".watched"]
        before = common["run"](*dump, src).stdout
        value, = [line.split()[1] for line in before.splitlines() if line.lstrip().startswith(b"0x")]
        assert value == src.read_bytes()[pos:pos+1].hex().encode()
        assert common["live"](src, src, 31)
        out = original.parent/f"header-out-{byte}.so"
        out.write_bytes(b"existing output")
        result = subprocess.run([tool, "--set-rpath", path, "--output", out, src], capture_output=True)
        if result.returncode:
            assert byte == 0 and out.read_bytes() == b"existing output"
        else:
            assert common["run"](*dump, out).stdout == before
            assert common["run"](tool, "--print-rpath", out).stdout == path+b"\n"
            assert common["live"](out, src, 31)


def continuation(tool, src, original, dest, seen):
    out = common["published"](tool,src,rename,dest)
    raw = out.read_bytes()
    fields, _, _, section, pos, pool = common["roots"](raw)
    ps, ss = rows(raw)
    strings = dict(ss)[section]
    assert len(raw) == original.stat().st_size and strings[1] == 3 and strings[2] & 2
    owner, = [p for _,p in ps if p[0] == 1 and p[1] & 4 and
              p[2] <= pos and pos+len(pool) <= p[2]+p[5] and
              strings[3] == p[3]+pos-p[2] and strings[3]+len(pool) <= p[3]+p[6]]
    needs, = [i for tag,i,_ in fields if tag == 1]
    vr, = [s for _,s in ss if s[1] == 0x6ffffffe]
    version, = [i for tag,i,_ in fields if tag == 0x6ffffffe]
    p, = [p for _,p in ps if p[0]==1 and p[3]<=version< p[3]+p[5]]
    assert vr[4] == p[2]+version-p[3] == 656 and ss[vr[6]][1][4] == pos
    assert struct.unpack_from("<I",raw,vr[4]+4)[0] == needs == 4371 and pool[needs:] == b"box\0"
    assert b"File: box " in common["run"]("readelf","-VW",out).stdout
    assert common["run"](tool,"--print-rpath",out).stdout == path+b"\n"
    assert common["live"](out,original,79) and observe(out,968)[1] == (79,46,seen)
    assert common["published"](tool,out,rename,"repeat").read_bytes() == raw
    inv = common["published"](tool,out,["--replace-needed","box","libold.so"],"reverse")
    assert common["live"](inv,original,31)
    provider = src.parent/"box"
    held = src.parent/"withdrawn"
    provider.rename(held)
    try:
        p,_ = observe(out,968)
        assert p.returncode and b"box: cannot open shared object file" in p.stderr
        assert observe(src,968)[1] == (31,46,seen)
    finally:
        held.rename(provider)
    print(dest, "pool",pos,len(pool),"PT_LOAD filesz/memsz",owner[5:7],"VA968",seen)


def aliases(tool, src):
    raw = src.read_bytes()
    ps,_ = rows(raw)
    (ph,load), = [r for r in ps if r[1][0] == 1 and r[1][2] == 0]
    end = load[5]
    slot, = [at for at,p in ps if p[0] == 0x6474e550]
    for case in ["bss","owns","adjacent","enrolled"]:
        data = bytearray(raw)
        va = end
        if case == "bss":
            struct.pack_into("<Q",data,ph+40,end+1)
        else:
            site = end if case == "owns" else end+4
            va += 0x90000
            struct.pack_into("<IIQQQQQQ",data,slot,1,4,site,site+0x90000,site+0x90000,1,1,65536)
            if case == "enrolled":
                object_at(data,va)
        file = src.parent/case
        file.write_bytes(data)
        assert observe(file,va)[1] == (31,46,0)
        out = src.parent/(case+"-out")
        p = subprocess.run([tool,*rename,"--output",out,file],capture_output=True)
        if case == "adjacent":
            assert p.returncode == 0 and observe(out,va)[1] == (79,46,ord("b"))
        else:
            assert p.returncode == 1 and not out.exists()


def check(work, tool, before):
    original = common["build"](work)
    header_subscribers(tool, original)
    raw = bytearray(original.read_bytes())
    object_at(raw,968)
    watched = work/"watched.so"
    watched.write_bytes(raw)
    for idx,(source,seen) in enumerate([(original,79),(watched,0)]):
        first = common["published"](tool,source,["--set-rpath",path],f"first-{idx}")
        continuation(tool,first,source,f"second-{idx}",seen)
        args = [*rename, "--set-rpath", path]
        joined = common["published"](tool, source, args, f"joined-{idx}")
        raw = joined.read_bytes()
        assert common["run"](tool, "--print-rpath", "--print-needed", joined).stdout == path+b"\nbox\n"
        assert b"File: box " in common["run"]("readelf", "-VW", joined).stdout
        _, answers = observe(joined, 968)
        assert answers[:2] == (79, 46)
        if source == watched:
            assert answers[2] == seen
        queried = work/f"joined-printed-{idx}"
        for flags, expected in [(["--print-rpath"], b"\n"), (["--print-needed"], b"libold.so\n"),
                                (["--print-rpath", "--print-needed"], b"\nlibold.so\n")]:
            reply = common["run"](tool, *flags, *args, "--output", queried, source)
            assert reply.stdout == expected and queried.read_bytes() == raw
        if source == original:
            aliases(tool,first)
        if before:
            old = common["published"](before,source,["--set-rpath",path],f"old-{idx}")
            data = old.read_bytes()
            labels = rows(data)[1][struct.unpack_from("<H",data,62)[0]][1]
            assert labels[4] == common["roots"](data)[-2]+4371 and data[labels[4]:labels[4]+4] == b"\0.sy"
            stage = gap["place"](old,b"box",labels[4]+labels[5],work/f"stage-{idx}")
            continuation(tool,stage,source,f"late-{idx}",seen)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tool",type=Path)
    parser.add_argument("--before",type=Path,help="a874af743 native to exercise its earlier physical outputs")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-gap-next-") as tmp:
        check(Path(tmp),args.tool.resolve(),args.before.resolve() if args.before else None)
