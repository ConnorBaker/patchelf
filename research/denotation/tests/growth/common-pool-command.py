"""Build an isolated patched command using selected Lake objects and run package comparisons."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import runpy
import shlex
import struct
import subprocess
import time

HERE = Path(__file__).resolve().parent
case = runpy.run_path(str(HERE / "pool-bound-demand.py"))
suite, root = case["suite"], case["root"]
gap, common, first = suite["gap"], suite["common"], suite["first"]


def build(w):
    import json
    b = root / "theory/.lake/build"
    native = b / "bin/patchelf-theory"
    if hashlib.sha256(native.read_bytes()).hexdigest() != "5e0f56db314bcde9432802e432017b6d2e907da02e63a43b4fb5480ee4f3c435":
        raise ValueError("replay requires the recorded selected comparator")
    def command(trace):
        return shlex.split(json.loads(trace.read_text())["log"][0]["message"])[1:]
    src = w / "Public.lean"
    src.write_bytes(subprocess.check_output(["git","show","393c467df:theory/ReplacementCmd.lean"],cwd=root))
    with (HERE / "common-pool-command.patch").open("rb") as patch:
        subprocess.run(["patch","-s",src],stdin=patch,check=True,cwd=w)
    cc = command(b / "ir/ReplacementCmd.c.o.export.trace")
    env = os.environ | {"LEAN_PATH":os.pathsep.join(str(p) for p in [b/"lib/lean",root/"editor/.lake/build/lib/lean"])}
    subprocess.run([Path(cc[0]).with_name("lean"),"--root="+str(w),"-c",w/"Public.c",src],check=True,env=env)
    subprocess.run([cc[0],"-c","-o",w/"Public.o",w/"Public.c",*cc[5:]],check=True)
    link = command(b/"bin/patchelf-theory.trace")
    args = w/"link.rsp"
    args.write_text((b/"bin/patchelf-theory.rsp").read_text().replace(str(b/"ir/ReplacementCmd.c.o.export"),str(w/"Public.o")))
    alt = w/"public-native"
    link[2:4] = [str(alt),"@"+str(args)]
    subprocess.run(link,check=True)
    return native,alt


def run(w):
    ordinary,experiment = build(w)
    def both(src,argv,expected,stamp):
        outputs = []
        has_print = argv[0] in ("--print-needed","--print-rpath")
        expected_stdout = subprocess.check_output([ordinary,argv[0],src]) if has_print else b""
        for tool,status in zip([ordinary,experiment],expected,strict=True):
            out = w/(stamp + "-" + tool.name)
            out.write_bytes(b"sentinel")
            load = os.getloadavg()
            affinity = sorted(os.sched_getaffinity(0))
            start = time.monotonic()
            p = subprocess.run([tool,*argv,"--output",out,src],capture_output=True)
            print(stamp,tool.name,p.returncode,round(time.monotonic()-start,3),
                  "load",tuple(round(v,1) for v in load),"allowed CPUs",affinity,flush=True)
            assert p.returncode == status and p.stdout == expected_stdout, (p.stderr,p.stdout)
            if status: assert out.read_bytes() == b"sentinel"
            if has_print:
                bare = w/(stamp+"-bare-"+tool.name)
                bare.write_bytes(b"sentinel")
                plain = subprocess.run([tool,*argv[1:],"--output",bare,src],capture_output=True)
                assert plain.returncode == status and plain.stdout == b""
                assert bare.read_bytes() == out.read_bytes()
            outputs.append((out,p.stdout))
        assert outputs[0][1] == outputs[1][1]
        return [o[0] for o in outputs]
    g = w/"gnu"
    g.mkdir()
    raw,slot,needed,owner,width,va = case["fixture"](g)
    env = common["ENV"] | {"LD_LIBRARY_PATH":str(g)}
    for at in (None,96,97):
        b = bytearray(raw)
        if at is not None: struct.pack_into("<BBHQQ",b,slot,1,0,0xfff1,at,1)
        src = g/"original.so"
        src.write_bytes(b)
        assert subprocess.check_output([ordinary,"--print-needed",src]) == b"libold.so\n"
        pub,out = both(src,["--print-needed",*gap["rename"]],(int(at==96),0),"subscriber-"+str(at))
        result = out.read_bytes()
        assert gap["observe"](out,va,env)[1] == (79,46,15)
        assert b"File: box " in common["run"]("readelf","-VW",out).stdout
        if at == 96:
            for pos,fmt,value in [(width,"<Q",275),(needed,"<Q",271),(owner,"<I",271)]:
                struct.pack_into(fmt,b,pos,value)
            assert b==result
        else:
            assert result==pub.read_bytes() and struct.unpack_from("<Q",result,width)[0]==279
        if at is not None: assert gap["observe"](out,at,env)[1] == (79,46,raw[at])
    # A stationary, empty, unallocated terminal section needs no relocation grant.
    b = bytearray(raw)
    ss = gap["rows"](b)[1]
    labels = ss[struct.unpack_from("<H",b,62)[0]][1][4]
    sh,_ = next((sh,s) for sh,s in ss if b.startswith(b".comment\0",labels+s[0]))
    struct.pack_into("<QQ",b,sh+24,len(b),0)
    src = g/"empty-last.so"
    src.write_bytes(b)
    assert gap["observe"](src,va,env)[1]==(31,46,15)
    pub,_ = both(src,["--print-needed",*gap["rename"]],(0,1),"empty-last")
    assert gap["observe"](pub,va,env)[1]==(79,46,15)
    # Moving the existing selected symbol from the low to the high byte reinstates the fixed winner.
    at = raw.find(struct.pack("<Q",va)+struct.pack("<Q",1),0)
    assert at != -1 and raw.count(struct.pack("<Q",va)+struct.pack("<Q",1)) == 1
    control = bytearray(raw)
    struct.pack_into("<Q",control,at,va+1)
    src = g/"neighbor.so"
    src.write_bytes(control)
    pub,out = both(src,["--print-needed",*gap["rename"]],(0,0),"prior-fixed")
    assert out.read_bytes()==pub.read_bytes() and struct.unpack_from("<Q",out.read_bytes(),needed)[0]==35
    assert gap["observe"](out,va+1,env)[1] == (79,46,0)
    library = w/"unversioned"
    library.mkdir()
    lib,*_ = suite["extent"].fixture(library,"A")
    src = suite["extent"].split(lib,True,False)
    pub,out = both(src,gap["rename"],(0,0),"unversioned")
    assert pub.read_bytes()==out.read_bytes()
    assert [n for k,n,_ in common["roots"](out.read_bytes())[0] if k==1]==[33]
    n = w/"native"
    n.mkdir()
    original = first.build(n,first.ZLIB)
    import ctypes, shutil
    z=ctypes.CDLL(str(first.ZLIB))
    z.zlibVersion.restype=ctypes.c_char_p
    (w/"p").mkdir()
    shutil.copy2(n/first.OLD,w/"p"/first.OLD)
    for path,label in [("$ORIGIN/p","short"),(first.RUNPATH,"long")]:
        pub,out = both(original,["--print-needed","--set-rpath",path],(0,0),label)
        assert out.read_bytes()==pub.read_bytes()
        out.chmod(0o755)
        first.execute(out,w/"p"/first.OLD,first.ZLIB,z.zlibVersion().decode())
    for arch in ("mips","mipsel"):
        src = root/"tests/no-rpath-prebuild"/("no-rpath-"+arch)
        both(src,["--print-rpath","--set-rpath",first.RUNPATH],(0,1),arch)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-common-pool-") as tmp:
        run(Path(tmp))
