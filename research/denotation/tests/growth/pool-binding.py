"""Compare two dynamic-table bindings on the same GNU-versioned AArch64 DSO."""
import argparse
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "theory/tests"))
from needed_version import provider, upstream
from table_extent import COMMAND, ENV, READERS, run


def build(work):
    for name, answer in [("libold.so", 31), ("box", 79)]:
        provider(work, name, answer, "PACKAGE_1")
    src = work / "without.so"
    run("cc", "-nostdlib", "-shared", "-fPIC", "-fuse-ld=bfd",
        "-Wl,--build-id=none,--hash-style=both,--spare-dynamic-tags=5",
        "-x", "c", "-", "-L" + str(work), "-lold", "-o", src, input=b"""
extern int answer(void); int call(void){return answer();}
int alias(void) __asm__("old.so"); int alias(void){return 46;} int x(void){return 7;}
""")
    return src


def roots(raw):
    return READERS["roots"](raw, *READERS["rows"](raw), equal_extents=False)


def live(file, original, expected):
    before = original.read_bytes()
    fields, *_, old = roots(before)
    va, = [i for tag,i,_ in fields if tag == 5]
    child = """import ctypes as c, sys
d = c.CDLL(sys.argv[1]); info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(d.call, c.c_void_p), c.byref(info))
print(d.call(), getattr(d, 'old.so')(), c.string_at(info[1]+int(sys.argv[2]),int(sys.argv[3])).hex())
"""
    p = subprocess.run([sys.executable, "-c", child, file, str(va), str(len(old))],
                       env=ENV | {"LD_LIBRARY_PATH": str(file.parent)}, capture_output=True)
    if expected is None:
        assert p.returncode and b"ELF load command address/offset not page-aligned" in p.stderr
    else:
        assert p.returncode == 0 and p.stdout.split()[:2] == [str(expected).encode(), b"46"], p.stderr
        return p.stdout.split()[2] == old.hex().encode()


def published(tool, src, args, name):
    out = src.parent / name
    run(tool, *args, "--output", out, src)
    return out


def three_tables(file, original, name):
    """Two separate section pools offer distinct old and new readings on both shared indices."""
    source = original.read_bytes()
    fs, *_, pool = roots(source)
    old, = [i for tag,i,_ in fs if tag == 1]
    add = []
    for label, spelling in [(".namedr", b"red"), (".linksr", b"blue")]:
        blob = bytearray(pool)
        blob[old:old+len(spelling)+1] = spelling + bytes(1)
        seed = file.parent / label
        seed.write_bytes(blob + spelling + bytes(1))
        add += ["--add-section", f"{label}={seed}"]
    out = file.parent / name
    run("objcopy", *add, original, out)
    data = bytearray(out.read_bytes())
    _, ss = READERS["rows"](data)
    labels = ss[struct.unpack_from("<H",data,62)[0]][1][4]
    byname = {bytes(READERS["spelling"](data, labels+s[0])): (i,at,s) for i,(at,s) in enumerate(ss)}
    _,a,real = byname[b".dynstr"]
    _,b,named = byname[b".namedr"]
    i,c,linked = byname[b".linksr"]
    struct.pack_into("<I",data,a,named[0])
    struct.pack_into("<II",data,b,real[0],3)
    struct.pack_into("<I",data,c+4,3)
    struct.pack_into("<I",data,byname[b".dynamic"][1]+40,i)
    if file != original:
        # Transport the ordinary two-root substitution to the same original with three roots.
        # Its prefix changes cover LOAD widths, GNU vn_file, the new payload and DYNAMIC words.
        post = file.read_bytes()
        olddir, = struct.unpack_from("<Q",source,40)
        for at,(oldbyte,newbyte) in enumerate(zip(source[:olddir],post[:olddir],strict=True)):
            if oldbyte != newbyte:
                assert data[at] == oldbyte
                data[at] = newbyte
        before_section = roots(source)[3]
        assert roots(post)[3] == before_section
        data[a+16:a+40] = post[before_section+16:before_section+40]
        _, ss = READERS["rows"](data)
    out.write_bytes(data)
    fields, *_, rt, table = roots(data)
    j, = [i for tag,i,_ in fields if tag == 1]
    areas = sorted([(rt,len(table)),(named[4],named[5]),(linked[4],linked[5])])
    assert all(p+n <= q for (p,n),(q,_) in zip(areas,areas[1:]))
    va, = [i for tag,i,_ in fields if tag == 0x6ffffffe]
    vr, = [s for _,s in ss if s[1] == 0x6ffffffe]
    ph, = [p for _,p in READERS["rows"](data)[0] if p[0]==1 and p[3]<=va< p[3]+p[5]]
    assert vr[4] == ph[2]+va-ph[3] and ss[vr[6]][1][4] == rt
    assert struct.unpack_from("<I",data,vr[4]+4)[0] == j
    spell = READERS["spelling"]
    assert spell(data,named[4]+j)==b"red" and spell(data,linked[4]+j)==b"blue"
    return out, j, spell(table,j)


def check(work, tool, cpp):
    src = build(work)
    assert live(src,src,31)
    rename = ["--replace-needed","libold.so","box"]
    resident = published(tool,src,rename,"box.so")
    assert live(resident,src,79)
    for file,name,index,provider_name,answer in [(src,"three-in.so",15,b"libold.so",31),
                                               (resident,"three-out.so",35,b"box",79)]:
        out,j,owner = three_tables(file,src,name)
        assert (j,owner) == (index,provider_name) and live(out,src,answer)
        original = file == src
        old,new = ("libold.so","box") if original else ("box","libold.so")
        req = ["--replace-needed",old,new]
        denied = subprocess.run([tool,*req,"--output",work/"declined",out],env=ENV,capture_output=True)
        assert denied.returncode == 1 and not (work/"declined").exists()
        next_file = published(cpp,out,req,"next-three.so")
        load = subprocess.run([sys.executable,"-c","import ctypes,sys; ctypes.CDLL(sys.argv[1])",next_file],
                              env=ENV | {"LD_LIBRARY_PATH":str(work)},capture_output=True)
        assert load.returncode != 0
        assert run(tool,"--print-needed",out).stdout == b"red\n"
    def spelling(size):
        return ("$ORIGIN:" + "a:"*size)[:size]
    for size, start in [(3128,932),(3129,196608),(4335,196608)]:
        n = spelling(size)
        out = published(tool,src,["--set-rpath",n],str(size))
        assert roots(out.read_bytes())[-2] == start and run(tool,"--print-rpath",out).stdout==n.encode()+b"\n"
        if size == 3128:
            assert live(out,src,31)
        else:
            live(out,src,None)
    long = spelling(4335)
    ref = published(cpp,src,["--set-rpath",long],"upstream.so")
    live(ref,src,31)
    for ordinal,editor in enumerate([tool,cpp]):
        live(published(editor,ref,rename,f"continuation{ordinal}"),src,79)
    print("Three section/loader readings, versioned calls, original pool, 3128/3129 boundary and mixed continuations checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool",type=Path,default=COMMAND)
    parser.add_argument("--upstream",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(prefix="elf-versioned-pool-") as tmp:
        work=Path(tmp)
        check(work,args.tool.resolve(),args.upstream or upstream(work))
