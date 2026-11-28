"""Exercise the original gold _DYNAMIC and a separate byte reader on seeded ADD-RPATH."""
import hashlib
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile

from runpy import run_path
here = Path(__file__).resolve().parent
fixture = run_path(here / "needed-abs64.py")
rows, pin, repo, env = (fixture[k] for k in ("rows", "PIN", "ROOT", "ENV"))
run = sp.run
long = "/lib/" + "r"*200

def compare(work, selected, broader, lean=None):
    script = sp.check_output(["git", "-C", repo, "show", pin + ":tests/property-rewrite.sh"])
    result = run(["sh", "-e"], cwd=work, input=script, capture_output=True,
                 env=env | dict(PATH="/usr/bin:/bin", LC_ALL="C", PATCHELF=str(selected),
                                TMPDIR=str(work), SEED="2085591", ITERS="10"))
    assert b"FAIL case 11: patchelf failed: --add-rpath" in result.stdout, result.stdout
    case = work / "property-fail-2085591-11"
    app = case / "app"
    if lean: run([lean,"--run",here/"GoldPathRoot.lean",app,long],check=True)
    raw = app.read_bytes()
    ps, pairs = rows(raw)
    ss = [s for _,s in pairs]
    si, dyn = next((i,s) for i,s in enumerate(ss) if s[1] == 6)
    ph, = [p for _,p in ps if p[0] == 2]
    assert (ph[2], ph[3], ph[5]) == (dyn[4], dyn[3], dyn[5])
    tab, = [s for s in ss if s[1] == 2]
    strings = ss[tab[6]]
    symbols = {p:struct.unpack_from("<IBBHQQ", raw, p) for p in range(tab[4],tab[4]+tab[5],24)}
    sym, = [p for p,(ix,*_) in symbols.items() if raw[strings[4]+ix:strings[4]+ix+9] == b"_DYNAMIC\0"]
    ix, info, vis, owner, va, length = symbols[sym]
    assert (info,vis,owner,va,length) == (1,2,si,dyn[3],dyn[5])
    slots = {k:dyn[3]+p-dyn[4]+8 for p in range(dyn[4],dyn[4]+dyn[5],16)
             if (k := struct.unpack_from("<Q", raw, p)[0]) in (5,10,29)}
    arg = ["--add-rpath", long]
    def edit(tool, file, out, okay):
        q = run([tool, "--print-rpath", *arg, "--output", out, file], capture_output=True)
        assert (q.returncode, q.stdout, out.exists()) == (0 if okay else 1, old, okay), q
        if okay: out.chmod(0o755)
    old = sp.check_output([broader, "--print-rpath", app])
    origdir = Path(os.fsdecode(old.rstrip(b"\n")))
    assert origdir.is_relative_to(work)
    origdir.mkdir(parents=True)
    provider = origdir / "libdep.so.0"
    provider.write_bytes((case/provider.name).read_bytes())
    out = work / "broader"
    edit(selected, app, work/"rejected", False)
    edit(broader, app, out, True)
    new = old.rstrip(b"\n") + b":" + long.encode()
    assert sp.check_output([broader, "--print-rpath", out]) == new+b"\n"
    assert sp.check_output([broader,"--print-needed",out]) == sp.check_output([broader,"--print-needed",app])
    probe = work/"watch.so"
    # Only the load bias is acquired afresh. All three operands are at original fixed VAs.
    c = r'''
#define _GNU_SOURCE
#include <link.h>
#include <stdio.h>
static int report(struct dl_phdr_info *i,size_t n,void *p) {
    (void)n; (void)p; if (*i->dlpi_name) return 0;
    unsigned long b=i->dlpi_addr;
    unsigned long size=*(volatile unsigned long *)(b+SIZE);
    unsigned long ptr=*(volatile unsigned long *)(b+PTR);
    unsigned long index=*(volatile unsigned long *)(b+INDEX);
    fprintf(stderr,"%lu %lu %lu %s\n",size,ptr-b,index,(char *)(ptr+index));
    return 1;
}
__attribute__((constructor)) static void watch(void) { dl_iterate_phdr(report,NULL); }
'''
    run(["cc","-shared","-fPIC","-Wall","-Werror","-x","c","-",
         f"-DPTR={slots[5]}",f"-DSIZE={slots[10]}",f"-DINDEX={slots[29]}","-o",probe],
        input=c.encode(),check=True)
    readings = []
    for file,expected in [(app,old.rstrip(b"\n")), (out,new)]:
        for extra in ({},{"LD_BIND_NOW":"1"}):
            q = run([file],env=env | extra | {"LD_PRELOAD":str(probe)},capture_output=True,check=True,cwd="/")
            ns,ptr,index,name = q.stderr.rstrip(b"\n").split(b" ",3)
            assert q.stdout == b"42" and name == expected
        readings.append(tuple(map(int,(ns,ptr,index))))
        trace = run([file],env=env | {"LD_DEBUG":"bindings","LD_BIND_NOW":"1"},capture_output=True,check=True)
        assert any(os.fsencode(provider) in l and b"`dep_value' [LIBDEP_1.0]" in l for l in trace.stderr.splitlines())
    assert readings[0][0]-readings[0][2] < len(new)+1 and all(x!=y for x,y in zip(*readings))
    provider.rename(work/"absent")
    assert run([out],env=env,capture_output=True).returncode == 127
    (work/"absent").rename(provider)
    assert sp.check_output([out],env=env) == b"42"
    alt = next(p for p,t in symbols.items() if t[1] == 4)
    for variant,win in [("rename",(False,False)),("empty",(True,True)),
                        ("lane0",(False,False)),("lane1",(False,False)),("lane2",(False,True))]:
        b = bytearray(raw)
        if variant == "rename": b[strings[4]+ix] = ord("X")
        elif variant == "empty": struct.pack_into("<Q",b,sym+16,0)
        else: struct.pack_into("<IBBHQQ",b,alt,ix,1,2,si,slots[10]+int(variant[-1]),1)
        path = work/variant
        path.write_bytes(b)
        for tool,ok in zip((selected,broader),win):
            dst = work/(variant+"-"+tool.name)
            edit(tool,path,dst,ok)
            if ok: assert sp.check_output([dst],env=env) == b"42"
    run_path(here/"gold-path-provider.py")["check"](work, selected, broader, app, provider, rows, env)
    print("original, published (DT_STRSZ, DT_STRTAB VA, RUNPATH index):", readings)
    print("sha256 original, broader:",*[hashlib.sha256(f.read_bytes()).hexdigest() for f in (app,out)])

if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="elf-gold-root-") as tmp:
        compare(Path(tmp), *(Path(p).resolve() for p in sys.argv[1:]))
