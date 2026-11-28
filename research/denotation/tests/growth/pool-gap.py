"""Read two between-LOAD representatives on the same AArch64 DSO through its original addresses."""
import argparse
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

common = runpy.run_path(str(Path(__file__).with_name("pool-binding.py")))
rows = common["READERS"]["rows"]


def place(src, name, origin, dest):
    """Move the old prefix, append a new spelling, and leave the DYNAMIC stop untouched."""
    data = bytearray(src.read_bytes())
    ps, ss = rows(data)
    dy, = [s for _, s in ss if s[1] == 6]
    ordinal = dy[6]
    header, pool = ss[ordinal]
    payload = data[pool[4]:pool[4]+pool[5]] + name + bytes(1)
    stop = origin + len(payload)
    (ph, first), (_, second) = [(at,p) for at,p in ps if p[0] == 1]
    assert first[2] == first[3] == 0 and first[5] <= origin < stop <= second[2]
    assert not any(data[origin:stop])
    data[origin:stop] = payload
    struct.pack_into("<QQ", data, ph+32, stop, stop)
    struct.pack_into("<QQQ", data, header+16, origin, origin, len(payload))
    symbols, = [s for _,s in ss if s[1] == 2]
    for i in range(symbols[4],symbols[4]+symbols[5],symbols[9]):
        if data[i+4] % 16 == 3 and struct.unpack_from("<H", data, i+6)[0] == ordinal:
            assert struct.unpack_from("<Q", data,i+8)[0] == pool[3]
            struct.pack_into("<Q",data,i+8,origin)
    for i in range(dy[4],dy[4]+dy[5],16):
        tag, = struct.unpack_from("<Q",data,i)
        if tag == 0:
            break
        if tag in (5,10):
            struct.pack_into("<Q",data,i+8,origin if tag == 5 else len(payload))
    dest.write_bytes(data)
    return dest


def watch(file, original=False):
    child = """import ctypes as c, sys
d=c.CDLL(sys.argv[1]); a=(c.c_void_p*4)()
assert c.CDLL(None).dladdr(c.cast(d.call,c.c_void_p),c.byref(a))
print(d.call(), getattr(d,'old.so')(), c.string_at(a[1]+968,1)[0])"""
    env = dict(common["ENV"])
    if original:
        env["LD_LIBRARY_PATH"] = str(file.parent)
    return tuple(map(int,subprocess.check_output([sys.executable,"-c",child,file],env=env).split()))


def public_gap(work, original, stock, name, theory, upstream):
    """Run the source implication and independently observe the elected ordinary output."""
    tool = theory / ".lake/build/bin/patchelf-theory"
    pos, observed, later = (932,79,90) if original == stock else (969,0,0)
    proof = Path(__file__).resolve().with_name("GapSource.lean")
    resource = subprocess.check_output(["lake","env","lean","--run",proof,original,name],cwd=theory)
    assert resource.strip() == f"some ({pos}, 67728)".encode(), resource
    out = common["published"](tool,original,["--set-rpath",name],"ordinary.so")
    assert out.stat().st_size == 67728 and common["roots"](out.read_bytes())[-2] == pos
    assert subprocess.check_output([tool,"--print-rpath",out]).rstrip(b"\n") == name
    assert common["live"](out,original,31) and watch(out) == (31,46,observed)
    args = ["--replace-needed","libold.so","box"]
    next_file = common["published"](upstream,out,args,"following.so")
    assert common["live"](next_file,original,79) and watch(next_file) == (79,46,later)
    unchanged = work/"unpublished"
    assert subprocess.run([tool,*args,"--output",unchanged,out],capture_output=True).returncode == 1
    assert not unchanged.exists()
    print(original.name,"certified and ordinary",pos,"original VA968",observed,"after upstream",later)


def check(work, tool, upstream, theory=None):
    stock = common["build"](work)
    name = (b"$ORIGIN:" + b"a:"*4335)[:4335]
    raw = bytearray(stock.read_bytes())
    symbols, = [s for _,s in rows(raw)[1] if s[1] == 2]
    pos = symbols[4] + 16*symbols[9]
    assert raw[pos+4] == 4
    struct.pack_into("<BBHQQ",raw,pos+4,1,0,0xfff1,968,1)
    enrolled = work/"declared.so"
    enrolled.write_bytes(raw)
    for original in [stock,enrolled]:
        assert watch(original,True) == (31,46,0) and common["live"](original,original,31)
        if theory:
            public_gap(work,original,stock,name,theory,upstream)
        for addr, observed, later in [(932,79,90),(4096,0,0)]:
            neutral = place(original,name,addr,work/"neutral.so")
            out = common["published"](tool,neutral,["--set-rpath",name],"edited.so")
            assert out.stat().st_size == original.stat().st_size == 67728
            assert common["roots"](out.read_bytes())[-2] == addr and common["live"](out,original,31)
            assert subprocess.check_output([tool,"--print-rpath",out]).rstrip(b"\n") == name
            assert watch(out) == (31,46,observed)
            rename = ["--replace-needed","libold.so","box"]
            result = common["published"](upstream,out,rename,"next.so")
            assert common["live"](result,original,79) and watch(result) == (79,46,later)
            fail = subprocess.run([tool,*rename,"--output",work/"declined",out],capture_output=True)
            assert fail.returncode == 1 and not (work/"declined").exists()
            print(original.name, "pool", addr, "watch", observed, "after upstream", later)

    if theory:
        raw = bytearray(stock.read_bytes())
        assert raw[932] == 0
        raw[932] = 1
        occupied = work/"occupied.so"
        occupied.write_bytes(raw)
        assert watch(occupied,True) == (31,46,0)
        candidate = theory/".lake/build/bin/patchelf-theory"
        dest = work/"unsupplied.so"
        assert subprocess.run([candidate,"--set-rpath",name,"--output",dest,occupied],capture_output=True).returncode == 1
        assert not dest.exists()
        neutral = place(occupied,name,4096,work/"late.so")
        good = common["published"](candidate,neutral,["--set-rpath",name],"late-edited.so")
        assert good.read_bytes()[932] == 1 and common["live"](good,occupied,31) and watch(good) == (31,46,0)


if __name__ == "__main__":
    opts = argparse.ArgumentParser(description=__doc__)
    opts.add_argument("tool",type=Path)
    opts.add_argument("upstream",type=Path)
    opts.add_argument("--theory",type=Path,help="add ordinary gap publication and original-source proof from this built Lean project")
    args = opts.parse_args()
    with TemporaryDirectory(prefix="elf-gap-read-") as d:
        check(Path(d),args.tool.resolve(),args.upstream.resolve(),args.theory.resolve() if args.theory else None)
