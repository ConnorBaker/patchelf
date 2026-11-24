"""GNU ELF64 LE and glibc. Usage: replay.py UPSTREAM EDITOR [NIX_SCANNER ZLIB_STORE_PATH]."""
from pathlib import Path
import hashlib
import os
import runpy
import struct
import subprocess
import sys
import tempfile
import zlib

here = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
prior = runpy.run_path(str(here.parent / "replay.py"))
sections, name, long = (prior[k] for k in ("sections", "NAME", "LONG"))
reference, editor = map(Path.resolve, map(Path, sys.argv[1:3]))
env = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD", "PATCHELF_DEBUG")}
env["LC_ALL"] = "C"


def run(*argv):
    return subprocess.check_output(argv, env=env)


def extent(path):
    b = path.read_bytes()
    off, ent, ss = sections(b)
    sy = next(s for s in ss if s[1] == 11)
    dyn = next(s for s in ss if s[1] == 6)
    ix = sy[6]
    st = ss[ix]
    tags = {tag: (p, val) for p in range(dyn[4], dyn[4]+dyn[5], 16)
            for tag, val in [struct.unpack_from("<QQ", b, p)]}
    pool = b[st[4]:st[4]+st[5]]
    names = set()
    for p in range(sy[4], sy[4]+sy[5], sy[9]):
        k, = struct.unpack_from("<I", b, p)
        names.add(pool[k:pool.index(0, k)])
    nextpos = min((s[4] for s in ss if s[1] != 8 and s[5] and s[4] >= st[4]+st[5]), default=len(b))
    return st, off+ent*ix+32, tags, names, nextpos


def minimum(names):
    nonempty = names - {b""}
    return 1 + sum(len(n)+1 for n in nonempty if not any(m != n and m.endswith(n) for m in nonempty))


def stock(d):
    src = d/"source.so"
    (d/"shared-rpath.c").write_bytes((prior["ROOT"]/"tests/shared-rpath.c").read_bytes())
    run("gcc", "-fdebug-prefix-map="+str(d)+"=/tmp/patchelf-final-options.YWDr6j6L/src/tests", "-fpic",
        "-g", "-O2", "-c", "shared-rpath.c", "-o", "shared-rpath.o")
    run("gcc", "-fpic", "-g", "-O2", "-Wl,--disable-new-dtags", "-shared", "-L.",
        "-Wl,-rpath=a_symbol_name", "-o", src, "shared-rpath.o")
    run("cc", here/"watch.c", "-o", d/"watch", "-ldl")
    st, _, tags, names, nextpos = extent(src)
    oldva = st[3]+tags[15][1]
    assert nextpos-st[4] == 104 and minimum(names) == st[5] == 103
    out = d/"edited"
    def count(file):
        raw = run("strings", file).splitlines()
        return tuple(sum(mark in line for line in raw) for mark in (name,b"XXXXXXXX"))
    print("source", hashlib.sha256(src.read_bytes()).hexdigest(), count(src), sorted(names))
    for tool in (reference, editor):
        for path, demand in [(long,149), ("shrt_rpth",113), (long+"__even_larger",162), (name[-9:].decode(),103)]:
            assert minimum(names | {path.encode()}) == demand
            earlier = d/"first" if path.endswith("__even_larger") else src
            if earlier != src:
                run(tool, "--set-rpath", long, "--output", earlier, src)
            run(tool, "--set-rpath", path, "--output", out, earlier)
            assert run(tool,"--print-rpath",out) == path.encode()+b"\n"
            assert extent(out)[3] == names
            result, original = run(d/"watch",out,hex(oldva)).split()
            assert result == b"73" and bytes.fromhex(original.decode()) == (
                name+b"\0" if tool==editor else b"Z"*(len(name)+1))
            oldpos=st[4]+tags[15][1]
            assert out.read_bytes()[oldpos:oldpos+len(name)+1] == bytes.fromhex(original.decode())
            expected = 3 + int(tool==editor and path != name[-9:].decode())
            assert count(out) == (expected, int(earlier != src))
            if len(sys.argv) == 5:
                assert not run(sys.argv[3],out,Path(sys.argv[4]).name)
            print("stock",tool.name,path,"minimum",demand,"origin",hex(extent(out)[0][4]),count(out),original.decode())


def compress_debug(src, dest):
    b = bytearray(src.read_bytes())
    off, stride, ss = sections(b)
    names = ss[struct.unpack_from("<H",b,62)[0]][4]
    for i,s in enumerate(ss):
        ini = names+s[0]
        if b[ini:b.index(0,ini)] != b".debug_str" or s[2] & 0x800: continue
        assert s[1] == 1 and not (s[2] & 2)
        data = bytes(b[s[4]:s[4]+s[5]])
        encoded = struct.pack("<IIQQ",1,0,len(data),s[8])+zlib.compress(data,9)
        new = (len(b)+7)//8*8
        b.extend(bytes(new-len(b))+encoded)
        b[s[4]:s[4]+s[5]] = bytes(s[5])
        row = off+i*stride
        struct.pack_into("<Q",b,row+8,s[2]|0x800)
        struct.pack_into("<QQ",b,row+24,new,len(encoded))
        struct.pack_into("<Q",b,row+48,8)
    dest.write_bytes(b)


def debug_counterexample(d):
    src, raw, out = d/"source.so", d/"before-compression", d/"with-compression"
    st,_,tags,_,_ = extent(src)
    addr=hex(st[3]+tags[15][1])
    dump = run("readelf","--debug-dump=info",src)
    hits = lambda f: sum(name in line for line in run("strings",f).splitlines())
    xs = lambda f: sum(b"XXXXXXXX" in line for line in run("strings",f).splitlines())
    for path in [long,long+"__even_larger","shrt_rpth"]:
        first = out if path.endswith("__even_larger") else src
        run(editor,"--set-rpath",path,"--output",raw,first)
        compress_debug(raw,out)
        assert hits(out)==3 and xs(out)==int(first==out)
        assert out.read_bytes()[st[4]+tags[15][1]:st[4]+tags[15][1]+len(name)+1]==name+b"\0"
        assert run(editor,"--print-rpath",out)==path.encode()+b"\n"
        assert extent(src)[3]==extent(out)[3] and dump==run("readelf","--debug-dump=info",out)
        assert run(d/"watch",out,addr).split()==[b"73",(name+b"\0").hex().encode()]
        print("compressed after SET",path,"GNU counts",hits(out),xs(out),"DWARF and old VA preserved")
    compress_debug(src,raw)
    for mode in ("already compressed","stripped"):
        if mode=="stripped": run("strip","--strip-unneeded","-o",raw,src)
        before=hits(raw)
        run(editor,"--set-rpath",long,"--output",out,raw)
        compress_debug(out,raw)
        assert hits(raw)==before+1
        print(mode,before,"to",hits(raw))


def package(d):
    old = "$ORIGIN/old:a_symbol_name"
    new = "$ORIGIN/longer-new-provider-directory"
    (d/"answer.c").write_text("int answer(void){return VALUE;}")
    (d/"client.c").write_text("extern int answer(void); int a_symbol_name; int result(void){return answer();}")
    for dirname, val in [("old",23), (new.split("/")[1],47)]:
        (d/dirname).mkdir()
        run("cc","-shared","-fPIC","-nostdlib",f"-DVALUE={val}", "answer.c","-Wl,-soname,libanswer.so","-o",d/dirname/"libanswer.so")
    (d/"gap.ld").write_text("SECTIONS { . = ALIGN(0x400); } INSERT AFTER .dynstr;")
    def value(file):
        return int(run(sys.executable,"-c","import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).result())",file))
    for gap in (False, True):
        src = d/"importer.so"
        run("cc","-fuse-ld=bfd","-shared","-fPIC","-nostdlib",*(["-Wl,-T,gap.ld"] if gap else []),
            "client.c","-Lold","-lanswer","-Wl,--disable-new-dtags,-rpath,"+old,"-o",src)
        st, sizefield, tags, names, nextpos = extent(src)
        orig = src.read_bytes()
        assert value(src) == 23 and name in names
        out = d/"ordinary.so"
        assert run(editor,"--print-rpath","--set-rpath",new,"--output",out,src) == old.encode()+b"\n"
        assert (extent(out)[0][4] == st[4]) == gap
        assert value(out) == 47 and run(reference,"--print-rpath",out) == new.encode()+b"\n"
        assert extent(out)[3] == names
        print("linked",gap,"pool",hex(st[4]),st[5],"headroom",nextpos-st[4]-st[5],"selected",hex(extent(out)[0][4]),value(out))
    payload = new.encode()+b"\0"
    pos = st[4]+st[5]
    assert nextpos-pos >= len(payload) and orig[pos:pos+len(payload)] == bytes(len(payload))
    for sh in (False,True):
        for dt in (False,True):
            b = bytearray(orig)
            b[pos:pos+len(payload)] = payload
            struct.pack_into("<QQ",b,tags[15][0],29,st[5])
            if sh: struct.pack_into("<Q",b,sizefield,st[5]+len(payload))
            if dt: struct.pack_into("<Q",b,tags[10][0]+8,st[5]+len(payload))
            out = d/"bounded.so"
            out.write_bytes(b)
            assert value(out) == 47 and extent(out)[3] == names
            assert (new.encode() in run("readelf","-dW",out)) == sh
            for tool in (reference,editor):
                again = d/"again"
                again.write_bytes(b"sentinel")
                q = subprocess.run([tool,"--print-rpath",out],capture_output=True,env=env)
                e = subprocess.run([tool,"--set-rpath","$ORIGIN/old","--output",again,out],capture_output=True,env=env)
                assert (q.returncode==0)==sh and q.stdout==(new.encode()+b"\n" if sh else b"")
                assert (e.returncode==0)==(sh and (dt or tool==reference))
                if e.returncode: assert again.read_bytes()==b"sentinel"
                else: assert value(again)==23
                print("bounds",sh,dt,tool.name,"guest",value(out),"print/set",q.returncode,e.returncode,e.stderr.decode().strip() or "ok")


def nix(d, scanner, store):
    kit = here.parent/"no-clobber/reback/store-references"
    key = store.name.split("-",1)[0].encode()
    run("cc",kit/"consumer.c","-o",d/"consume","-ldl")
    (d/"import.c").write_text((kit/"package.c").read_text()+"\nint a_symbol_name;")
    oldlib = store/"lib"
    dirs = ["next-"+"n"*80,"last-"+"l"*100]
    for i,dirname in enumerate(dirs):
        (d/dirname).mkdir()
        (d/"provider.c").write_text(f'const char *zlibVersion(void){{return "provider-{i}";}}')
        run("cc","-shared","-fPIC","provider.c","-Wl,-soname,libz.so.1","-o",d/dirname/"libz.so.1")
    for shared in (False,True):
        src=d/"import-z.so"
        oldpath=str(oldlib)+(":a_symbol_name" if shared else "")
        run("cc","-fuse-ld=bfd","-shared","-fPIC","-O2","import.c",
            "-Wl,--build-id=none,--disable-new-dtags,-rpath,"+oldpath,"-L"+str(oldlib),"-l:libz.so.1","-o",src)
        for tool in (reference,editor):
            file = src
            for i,dirname in enumerate([None,*dirs]):
                if dirname:
                    out=d/f"z-{i}.so"
                    new="$ORIGIN/"+dirname
                    assert run(tool,"--set-rpath",new,"--output",out,file)==b""
                    assert run(tool,"--print-rpath",out)==new.encode()+b"\n"
                    file=out
                version,actual = run(d/"consume",file).decode().splitlines()
                want = d/dirname if dirname else oldlib
                assert Path(actual).resolve() == (want/"libz.so.1").resolve()
                if dirname: assert version==f"provider-{i-1}"
                assert name in extent(file)[3]
                count=file.read_bytes().count(key)
                assert count == int(dirname is None or (shared and tool==reference))
                assert run(scanner,file,store.name,"11111111111111111111111111111111-absent").splitlines()==([key] if count else [])
                print("zlib",shared,tool.name,i,"raw/NAR",count,bool(count),"provider",version)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-path-capacity-") as td:
        os.chdir(td)
        stock(Path(td))
        debug_counterexample(Path(td))
        package(Path(td))
        if len(sys.argv)==5: nix(Path(td),sys.argv[3],Path(sys.argv[4]))
