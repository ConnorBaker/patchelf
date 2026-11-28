"""AArch64 GNU/Linux, GNU ld/cc and a built pinned theory with lake on PATH.
Give one or more historical ordinary editors, or select the expected public
contract with --uniform (single physical version origin) or --candidate (per world).
"""
import ctypes
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory


def consumer_slot():
    got, = (row.split()[0] for row in subprocess.check_output(["readelf","-Wr","consumer.so"],text=True).splitlines()
            if "R_AARCH64_JUMP_SLOT" in row and "api@V1" in row)
    return int(got,16)


def observe(lazy=False):
    lib = ctypes.CDLL(str(Path("provider.so").resolve()))
    ld = ctypes.CDLL(None)
    ld.dlvsym.argtypes = [ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
    ld.dlvsym.restype = ctypes.c_void_p
    values = []
    for version in (b"V1",b"V2"):
        p = ld.dlvsym(lib._handle,b"api",version)
        values.append(ctypes.CFUNCTYPE(ctypes.c_int)(p)() if p else None)
    print(lib.api(),*values,flush=True)
    try:
        client = ctypes.CDLL(str(Path("consumer.so").resolve()), mode=os.RTLD_LAZY if lazy else os.RTLD_NOW)
        print(client.call())
        info = (ctypes.c_void_p*4)()
        assert ld.dladdr(ctypes.cast(client.call,ctypes.c_void_p),ctypes.byref(info))
        offset = consumer_slot()
        assert ctypes.c_void_p.from_address(info[1]+offset).value == ld.dlvsym(lib._handle,b"api",b"V1")
    except OSError as exc:
        assert "undefined symbol: api, version V1" in str(exc)
        print("missing api@V1")


def scattered(src, tag, vers):
    buf = bytearray(src)
    buf.extend(bytes(0x35000-len(buf)))
    word = buf[vers[4]:vers[4]+vers[5]]
    for start in (0x20000,0x30000):
        buf[start:start+len(word)] = word
    ph = struct.Struct("<IIQQQQQQ")
    assert [ph.unpack_from(buf,64+n*56)[0] for n in (3,4)] == [4,0x6474e550]
    ph.pack_into(buf,64+3*56,1,4,0x20000,0x30000,0x30000,4096,4096,65536)
    struct.pack_into("<Q",buf,tag+8,0x30000)
    for name,offset in (("single",0x23000),("split",0x33000),("split-distinct",0x33000)):
        ph.pack_into(buf,64+4*56,1,4,offset,0x33000,0x33000,4096,4096,65536)
        if name == "split-distinct":
            struct.pack_into("<H",buf,0x30002,29)
        Path(name).write_bytes(buf)


def world_reads(file):
    root = script.parents[4]
    raw = subprocess.check_output(["lake","env","lean","--run",script.with_name("VersionWordWorlds.lean"),
                                   Path(file).resolve()],cwd=root/"theory",text=True)
    return [tuple(map(int,line.split())) for line in raw.splitlines()]


def main(work, tools, inspect=None, mode="old", worlds=False):
    os.chdir(work)
    def cc(code, out, *args):
        subprocess.run(["cc","-shared","-nostdlib","-fPIC","-Wl,--hash-style=gnu",*args,
                        "-x","c","-","-o",out],input=code,text=True,check=True)
    Path("old").mkdir()
    Path("new").mkdir()
    cc("int marker(void){return 97;}","old/libmarker.so","-Wl,-soname,libmarker.so")
    Path("new/libmarker.so").write_bytes(Path("old/libmarker.so").read_bytes())
    Path("versions").write_text("V1 {global: api;}; V2 {global: extra; local: *;} V1;\n")
    cc("int api(void){return 35;} int extra(void){return 88;}","provider.so","-Lold",
       "-Wl,--version-script=versions,-soname,provider.so,--disable-new-dtags,-rpath,$ORIGIN/old,--no-as-needed","-lmarker")
    cc('extern int api(void); __asm__(".symver api,api@V1"); int call(void){return api();}',"consumer.so",
       "-Wl,-rpath,$ORIGIN,--no-as-needed","-L.","-l:provider.so")
    src = bytearray(Path("provider.so").read_bytes())
    assert b"There are no relocations" in subprocess.check_output(["readelf","-Wr","provider.so"])
    rows = lambda fmt,offset,size,count: [struct.unpack_from(fmt,src,offset+i*size) for i in range(count)]
    u = lambda fmt,offset: struct.unpack_from(fmt,src,offset)[0]
    ps = rows("<IIQQQQQQ",u("<Q",32),56,u("<H",56))
    ss = rows("<IIQQQQIIQQ",u("<Q",40),64,u("<H",60))
    d, = (r for r in ps if r[0] == 2)
    tags = {u("<Q",i):i for i in range(d[2],d[2]+d[5],16)}
    sym, = (r for r in ss if r[1] == 11)
    pool = ss[sym[6]][4]
    ordinal, = (i for i in range(sym[5]//24) if src.startswith(b"api\0",pool+u("<I",sym[4]+24*i)))
    vers, = (r for r in ss if r[1] == 0x6fffffff)
    names, = (r for r in ss if r[1] == 0x6ffffffd)
    assert ordinal == 1 and u("<H",vers[4]+2*ordinal) == 2
    pos = names[4]
    while True:
        index, advance = u("<H",pos+4),u("<I",pos+16)
        if index in (2,3):
            struct.pack_into("<H",src,pos+4,{2:15,3:29}[index])
        if advance == 0:
            break
        pos += advance
    start = tags[15]-2*ordinal
    src[vers[4]:vers[4]+vers[5]] = src[start:start+vers[5]]
    Path("disjoint").write_bytes(src)
    struct.pack_into("<Q",src,tags[0x6ffffff0]+8,d[3]+start-d[2])
    Path("alias").write_bytes(src)

    def check(file, changed):
        Path("provider.so").write_bytes(Path(file).read_bytes())
        for eager in (False,True):
            env = {k:v for k,v in os.environ.items() if k not in ("LD_PRELOAD","LD_LIBRARY_PATH","LD_BIND_NOW")}
            if eager:
                env["LD_BIND_NOW"] = "1"
            result = subprocess.run([sys.executable,script,"--observe",*([] if eager else ["lazy"])],capture_output=True,text=True,env=env)
            if changed and not eager:
                assert result.returncode == 127 and result.stdout == "35 None 35\n",result
                assert "undefined symbol: api, version V1" in result.stderr,result
            else:
                assert result.returncode == 0,result
                assert result.stdout == ("35 None 35\nmissing api@V1\n" if changed else "35 35 None\n35\n"),result
        if inspect:
            inspect(Path(file).resolve(),changed)
    if worlds:
        scattered(Path("disjoint").read_bytes(),tags[0x6ffffff0],vers)
    for tool in tools:
        def edit(src, dst, *flags):
            subprocess.run([tool,*flags,"--set-rpath","$ORIGIN/new","--output",dst,src],check=True)
            assert subprocess.check_output([tool,"--print-rpath",dst]) == b"$ORIGIN/new\n"
        for name in ("disjoint","alias"):
            check(name,False)
            edit(name,"out")
            check("out",name == "alias" and mode == "old")
        edit("out","repeated")
        assert Path("out").read_bytes() == Path("repeated").read_bytes()
        edit("alias","forced","--force-rpath")
        check("forced",False)
        # The complete original version array is already present in the declared
        # section of this same emitted file. Redirect the pointer to that copy.
        good = bytearray(Path("out").read_bytes())
        assert u("<Q",tags[0x6ffffff0]) == struct.unpack_from("<Q",good,tags[0x6ffffff0])[0]
        struct.pack_into("<Q",good,tags[0x6ffffff0]+8,vers[3])
        Path("repair").write_bytes(good)
        check("repair",False)
        if mode != "old":
            # Keep the old copy installed and withdraw only the new one.
            Path("provider.so").write_bytes(Path("out").read_bytes())
            Path("new/libmarker.so").rename("new/withdrawn")
            attempt = subprocess.run([sys.executable,script,"--observe"],capture_output=True,text=True)
            assert attempt.returncode != 0 and "libmarker.so" in attempt.stderr, attempt
            Path("new/withdrawn").rename("new/libmarker.so")
        if worlds:
            for name in ("single","split","split-distinct"):
                check(name,False)
                source = world_reads(name)
                expected_pos = [0x20002]*2 + [0x20002 if name == "single" else 0x30002]*3
                expected_words = [15]*2 + [29 if name == "split-distinct" else 15]*3
                assert source == list(zip([4096,8192,16384,32768,65536],expected_pos,expected_words)), source
                dst = name+".out"
                Path(dst).unlink(missing_ok=True)
                result = subprocess.run([tool,"--set-rpath","$ORIGIN/new","--output",dst,name],capture_output=True)
                if mode == "uniform" and name != "single":
                    assert result.returncode == 1 and not Path(dst).exists(), result
                    continue
                assert result.returncode == 0,result
                assert subprocess.check_output([tool,"--print-rpath",dst]) == b"$ORIGIN/new\n"
                published = world_reads(dst)
                assert [(q,v) for q,_,v in published] == [(q,v) for q,_,v in source], published
                check(dst,False)
        print(f"{tool}: passed original, published, repeat, forced and repair checks ({mode})")


if __name__ == "__main__":
    script = Path(__file__).resolve()
    if sys.argv[1:] in (["--observe"], ["--observe","lazy"]):
        observe(len(sys.argv)>2)
    else:
        assert sys.argv[1:], "supply the ordinary editor executable"
        args = sys.argv[1:]
        mode = args.pop(0)[2:] if args[0] in ("--candidate","--uniform") else "old"
        tools = [Path(arg).resolve() for arg in args]
        assert tools, "supply the ordinary editor executable"
        with TemporaryDirectory(prefix="elf-export-version-") as work:
            main(work,tools,mode=mode,worlds=True)
