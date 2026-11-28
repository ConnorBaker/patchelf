"""One AArch64 GNU DSO both imports leaf@DEP and exports api@@PUB. Run with the selected editor."""
import ctypes as C
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess as sp
import sys
import tempfile

from metadata import read


def guest(mode):
    wrapper = C.CDLL("./wrapper.so", mode=mode)
    lookup = C.CDLL(None).dlvsym
    lookup.argtypes, lookup.restype = [C.c_void_p, C.c_char_p, C.c_char_p], C.c_void_p
    calls = []
    for version in [b"PUB", b"DEP"]:
        ptr = lookup(wrapper._handle, b"api", version)
        calls.append(C.CFUNCTYPE(C.c_int)(ptr)() if ptr else None)
    print(wrapper.api(), *calls, flush=True)
    print(C.CDLL("./caller.so", mode=mode).call(), flush=True)


def build():
    def cc(out, code, *flags):
        sp.run(["cc", "-fPIC", "-shared", "-nostdlib", "-Wl,--hash-style=gnu", "-x", "c", "-",
                *flags, "-o", out], input=code, text=True, check=True)
    Path("old").mkdir()
    Path("new").mkdir()
    Path("dep.map").write_text("DEP { global: leaf; local: *; };")
    Path("wrap.map").write_text("PUB { global: api; local: *; };")
    cc("old/libdep.so", "int leaf(void){return 31;}", "-Wl,--version-script=dep.map,-soname,libdep.so")
    shutil.copyfile("old/libdep.so","new/libdep.so")
    cc("wrapper.so", 'extern int leaf(void); int api(void){return leaf()+4;}\n'
       '__asm__(".pushsection .alternate,\\"a\\"\\n.balign 2\\n.space 8\\n.popsection");',
       "-Wl,--version-script=wrap.map,-soname,wrapper.so,--disable-new-dtags,-rpath,$ORIGIN/old", "-Lold", "-ldep")
    cc("caller.so", 'extern int api(void); __asm__(".symver api,api@PUB"); int call(void){return api();}',
       "-Wl,-rpath,$ORIGIN", "-L.", "-l:wrapper.so")
    assert "leaf@DEP" in read("wrapper.so", "-r") and "api@PUB" in read("caller.so", "-r")
    return bytearray(Path("wrapper.so").read_bytes())


def check(tool):
    linked = build()
    # The four version roles, including a mapped alternate, lie in the first identity-mapped LOAD.
    sec = {n: (int(va,16),int(off,16)) for n,va,off in
           re.findall(r"\[\s*\d+\]\s+(\S+)\s+\S+\s+([\da-f]+)\s+([\da-f]+)",read("wrapper.so","-S"))}
    sym, defs, needs, spare = (sec[n][1] for n in (".gnu.version",".gnu.version_d",".gnu.version_r",".alternate"))
    assert all(a == b for n,(a,b) in sec.items() if n.startswith(".gnu.version") or n == ".alternate")
    dyn = sec[".dynamic"][1]
    stop = next(a for a in range(dyn, len(linked), 16) if struct.unpack_from("<Q",linked,a)[0]==0)
    (ptr,) = (a+8 for a in range(dyn,stop,16) if struct.unpack_from("<Q",linked,a)[0]==0x6ffffff0)
    assert struct.unpack_from("<Q",linked,ptr) == (sym,) and struct.unpack_from("<4H",linked,sym)==(0,3,2,2)
    definition = defs + struct.unpack_from("<I",linked,defs+16)[0] + 4
    requirement = needs + struct.unpack_from("<I",linked,needs+8)[0] + 6
    assert struct.unpack_from("<H",linked,definition)==(2,) and struct.unpack_from("<H",linked,requirement)==(3,)
    clean = {k:v for k,v in os.environ.items() if not k.startswith("LD_")}
    for active in (sym,spare):
        src = bytearray(linked)
        struct.pack_into("<Q",src,ptr,active)
        for a in {sym,active}:
            struct.pack_into("<4H",src,a,0,15,29,29)
        struct.pack_into("<H",src,definition,29)
        struct.pack_into("<H",src,requirement,15)
        Path("source").write_bytes(src)
        Path("ordinary").unlink(missing_ok=True)
        assert sp.check_output([tool,"--print-rpath","--set-rpath","$ORIGIN/new","--output","ordinary","source"])==b"$ORIGIN/old\n"
        published = Path("ordinary").read_bytes()
        assert sp.check_output([tool,"--print-rpath","ordinary"])==b"$ORIGIN/new\n"
        for case in ("source","ordinary","full","miss-export","miss-def"):
            b = bytearray(src if case=="source" else published)
            assert struct.unpack_from("<Q",b,ptr)==(active,) and struct.unpack_from("<4H",b,active)==(0,15,29,29)
            if case not in ("source","ordinary"):
                struct.pack_into("<4H",b,sym,0,29,15,15)
                struct.pack_into("<4H",b,active,0,29,15,29 if case=="miss-export" else 15)
                struct.pack_into("<H",b,requirement,29)
                if case!="miss-def":
                    struct.pack_into("<H",b,definition,15)
            Path("wrapper.so").write_bytes(b)
            # In the split case the named halfwords are all corrected even on the failed export.
            if case=="miss-export" and active!=sym:
                assert struct.unpack_from("<4H",b,sym)==(0,29,15,15)
                assert read("wrapper.so","-V").splitlines()[3].strip().endswith("1d (DEP)")
            for mode in (os.RTLD_LAZY,os.RTLD_NOW):
                q = sp.run([sys.executable,"-B",__file__,"guest",str(mode)], env=clean,capture_output=True,text=True)
                if case in ("source","ordinary","full"):
                    assert q.returncode==0 and q.stdout=="35 35 None\n35\n",q
                else:
                    assert q.returncode and ("api, version PUB" if case=="miss-export" else "leaf, version PUB") in q.stderr,q
                    assert q.stdout==("35 None 35\n" if case=="miss-export" else ""),q
            print(hex(active), case, q.stdout.strip().replace("\n"," / "), q.stderr.strip().split(":")[-1])


if __name__ == "__main__":
    if sys.argv[1]=="guest":
        guest(int(sys.argv[2]))
    else:
        editor = Path(sys.argv[1]).resolve()
        with tempfile.TemporaryDirectory(prefix="elf-mixed-version-") as d:
            os.chdir(d)
            check(editor)
