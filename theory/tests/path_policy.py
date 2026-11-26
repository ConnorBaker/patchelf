"""Observe path mode on a real main → middle → leaf chain and through the public CLI."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import struct
import subprocess

from needed_version import upstream
from replacement_command import COMMAND
from table_extent import ENV, READERS, run

RPATH, RUNPATH = 15, 29


def package(root):
    for directory, value in [("A",31),("B",79)]:
        lib = root/directory
        lib.mkdir()
        run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,libleaf-path.so","-x","c","-",
            "-o",lib/"libleaf-path.so",input=f"int leaf(void){{return {value};}}".encode())
        run("cc","-shared","-fPIC","-nostdlib","-Wl,-soname,libmiddle-path.so","-x","c","-",
            "-L"+str(lib),"-lleaf-path","-o",lib/"libmiddle-path.so",
            input=f"extern int leaf(void); int middle(void){{return leaf()+{int(directory=='B')};}}".encode())
    (root/"leaf-only").mkdir()
    shutil.copy2(root/"A/libleaf-path.so",root/"leaf-only/libleaf-path.so")
    src = root/"main"
    run("cc","-fPIE","-pie","-rdynamic","-Wl,--spare-dynamic-tags=6","-x","c","-",
        "-L"+str(root/"A"),"-lmiddle-path","-Wl,-rpath-link,"+str(root/"A"),"-o",src,
        input=b"int A(void){return 0;} int B(void){return 0;} extern int middle(void); int main(void){return middle();}")
    return src


def roots(raw):
    fields, *_, pool = READERS["roots"](raw,*READERS["rows"](raw))
    return [(tag,READERS["spelling"](pool,idx)) for tag,idx,_ in fields if tag in (RPATH,RUNPATH)], fields, pool


def declared(src, pairs):
    raw = bytearray(src.read_bytes())
    active, fields, pool = roots(raw)
    assert not active
    stop = fields[-1][2]+8
    for j,(tag,s) in enumerate(pairs):
        pos = stop+16*j
        assert raw[pos:pos+32] == bytes(32)
        struct.pack_into("<QQ",raw,pos,tag,pool.index(s+b"\0") if s else 0)
    file = src.with_name("declared")
    file.write_bytes(raw)
    file.chmod(0o755)
    return file


def guest(file, search=None):
    env = ENV if search is None else dict(ENV, LD_LIBRARY_PATH=search)
    p = subprocess.run([file],cwd=file.parent,env=env,capture_output=True)
    if p.returncode == 127:
        assert b"error while loading shared libraries" in p.stderr
    return p.returncode


def store_reference(tool, root):
    old = b"/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib"
    store_hash = old.split(b"/")[3].split(b"-")[0]
    counts = []
    for shared in (False,True):
        source, out = root/"library", root/"result"
        flags = [b"-Wl,-rpath,"+old]+([b"-Wl,-soname,"+old] if shared else [])
        run("cc","-shared","-fPIC","-nostdlib",*flags,"-x","c","-","-o",source,
            input=b"int A(void){return 31;}")
        assert source.read_bytes().count(store_hash) == 1
        run(tool,"--set-rpath","A","--output",out,source)
        assert run(tool,"--print-rpath",out).stdout == b"A\n"
        assert run(tool,"--print-soname",out).stdout == (old+b"\n" if shared else b"")
        counts.append(out.read_bytes().count(store_hash))
    return counts


def exercise(tool, src, reference=False):
    a,b = b"A",b"B"
    out = src.with_name("edited")
    def case(rows, op, value, expected, *, force=False, may_refuse=False):
        file = declared(src,rows)
        before = file.read_bytes()
        elected = next((s for t,s in reversed(rows) if t == RUNPATH),rows[-1][1] if rows else b"")
        assert run(tool,"--print-rpath",file).stdout == elected+b"\n"
        opts = (["--force-rpath"] if force else [])+[op,value]
        quiet = None
        for args,stdout in [(opts,b""),(["--print-rpath",*opts],elected+b"\n"),
                            ([*opts,"--print-rpath"],elected+b"\n")]:
            out.write_bytes(b"previous publication")
            out.chmod(0o755)
            p = subprocess.run([tool,*args,"--output",out,file],env=ENV,capture_output=True)
            assert file.read_bytes() == before and p.stdout == stdout, (args,p.stderr,p.stdout)
            if p.returncode:
                assert may_refuse and not reference and out.read_bytes() == b"previous publication", (rows,args,p.stderr)
            else:
                assert roots(out.read_bytes())[0] == expected, (rows,args,roots(out.read_bytes())[0],expected)
            actual = (p.returncode,out.read_bytes())
            if quiet is None: quiet = actual
            assert quiet == actual
        return not quiet[0]

    for tag,value in [(RPATH,a),(RUNPATH,a)]:
        assert case([],"--set-rpath",value,[(tag,value)],force=tag==RPATH)
        assert (guest(out),guest(out,"B")) == ((31,31) if tag==RPATH else (127,80))
    for old,new in [(RPATH,RUNPATH),(RUNPATH,RPATH)]:
        assert case([(old,a)],"--set-rpath",a,[(new,a)],force=new==RPATH)
        assert (guest(out),guest(out,"B")) == ((31,31) if new==RPATH else (127,80))
    assert case([],"--set-rpath",b"",[])
    assert case([(RPATH,b"")],"--set-rpath",b"",[(RUNPATH,b"")])
    assert case([(RUNPATH,b),(RUNPATH,b)],"--set-rpath",a,[(RUNPATH,b),(RUNPATH,a)])
    assert (guest(out),guest(out,"leaf-only")) == (127,31)

    # Last RUNPATH wins even when an RPATH follows it. Conversion can expose
    # an earlier RUNPATH without changing a single path spelling.
    mixed = [(RUNPATH,a),(RUNPATH,b),(RPATH,a)]
    original = declared(src,mixed)
    assert (guest(original),guest(original,"leaf-only")) == (127,32)
    if case(mixed,"--set-rpath",b,[(RUNPATH,a),(RPATH,b),(RPATH,a)],force=True,may_refuse=True):
        assert run(tool,"--print-rpath",out).stdout == a+b"\n"
        assert (guest(out),guest(out,"leaf-only")) == (127,31)
    assert case([],"--add-rpath",b,[(RUNPATH,b)])
    assert (guest(out),guest(out,"A")) == (127,31)
    assert case([(RPATH,a)],"--add-rpath",b,[(RPATH,a+b":"+b)],force=True)
    assert guest(out) == 31


if __name__ == "__main__":
    with TemporaryDirectory(prefix="path-policy-") as temp:
        work = Path(temp)
        src = package(work)
        reference = upstream(work)
        exercise(reference,src,reference=True)
        assert store_reference(reference,work) == [0,1]
        exercise(COMMAND,src)
        counts = store_reference(COMMAND,work)
        assert counts[1] == 1
        print("store hash occurrences after replacing unshared and SONAME-shared paths:",counts)
