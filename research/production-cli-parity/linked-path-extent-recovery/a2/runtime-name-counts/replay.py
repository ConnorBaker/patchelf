"""Build and query AArch64 ELF64 test objects in a new directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import struct
import subprocess
import sys
from shadows import generate

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
for option in ("lean","imports","cli-imports","work"):
    parser.add_argument("--"+option, required=True, type=Path)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
assert platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == 4096
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[args.imports.resolve(),args.cli_imports.resolve()])))
lean = args.lean.resolve()
def run(*cmd,checked=True):
    result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
    if checked:
        result.check_returncode()
        return result.stdout
    return result
def sections(data):
    off = struct.unpack_from("<Q",data,40)[0]
    num = struct.unpack_from("<H",data,60)[0]
    return [(pos,struct.unpack_from("<IIQQQQIIQQ",data,pos)) for pos in range(off,off+64*num,64)]
def digest(data):
    return hashlib.sha256(data).hexdigest()

for stem in ("provider","exports","local","imports"):
    run("cc","-fPIC","-c",here/(stem+".c"),"-o",stem+".o")
run("ld","-shared","--hash-style=gnu","-soname","libcount-provider.so","-o","libcount-provider.so","provider.o")
run("cc","-O2","-Wall",here/"driver.c","-ldl","-o","driver")
normal, omitted, guests = {}, [], {}
for case in ("imports","exports","local"):
    for hashing in ("gnu","both"):
        stem = f"{case}-{hashing}"
        name=stem+".so"
        run("ld","-shared","--hash-style="+hashing,"-rpath","$ORIGIN","-o",name,case+".o","-L.","--as-needed","-lcount-provider")
        b = bytearray((work/name).read_bytes())
        sym = next(at for at,row in sections(b) if row[1]==11)
        for mode in ("original","zero","untyped","noSHT"):
            source = name if mode=="original" else stem+"-"+mode+".so"
            c=b.copy()
            if mode=="zero": struct.pack_into("<Q",c,sym+32,0)
            if mode=="untyped": struct.pack_into("<I",c,sym+4,1)
            if mode=="noSHT":
                for at,n in [(40,8),(60,2),(62,2)]:c[at:at+n]=bytes(n)
            (work/source).write_bytes(c)
            guests[source] = run("./driver",case,"./"+source).strip()
            if mode=="noSHT": omitted.append(source)
            else: normal[source]=(case,hashing)
run("ld","-shared","--hash-style=sysv","-rpath","$ORIGIN","-o","exports-sysv.so","exports.o")
b=bytearray((work/"exports-sysv.so").read_bytes())
ht=next(r[4] for _,r in sections(b) if r[1]==5)
struct.pack_into("<I",b,ht+4,1)
(work/"exports-sysv-under.so").write_bytes(b)
guests["exports-sysv-under.so"]=run("./driver","exports","./exports-sysv-under.so").strip()
generate(work)
for case in ["nominal","shadow","split"]:
    name="hash-"+case+".so"
    code='import ctypes,sys; f=getattr(ctypes.CDLL("./"+sys.argv[1]),"export42",None); print(f() if f else "absent")'
    guests[name]=run(sys.executable,"-c",code,name).strip()
    assert guests[name]==("42" if case=="shadow" else "absent")

proof=run(lean,"-DwarningAsError=true",here/"Laws.lean")
names=[*normal,"exports-sysv-under.so","hash-nominal.so","hash-shadow.so","hash-split.so"]
lines=run(lean,"-DwarningAsError=true","--run",here/"Probe.lean",*names).splitlines()
observations={}
for line in lines:
    name,page,origin,fields=line.split(" ",3)
    pair=re.findall(r"(\w+) := (none|some \d+|\d+)",fields)
    values={k:None if v=="none" else int(v.split()[-1]) for k,v in pair}
    assert len(values)==5
    observations.setdefault(name,{})[page]=values
    if name in normal:
        case,hashing=normal[name]
        assert values["gnuExports"]==(4 if case=="exports" else 0)
        assert values["rela"]==(4 if case=="imports" else 0)
        assert values["jmprel"]==(3 if case=="imports" else 0)
        assert values["sysvDeclared"]==(None if hashing=="gnu" else (1 if case=="local" else 4))
    elif name=="exports-sysv-under.so":
        assert values["sysvDeclared"]==1 and values["sysvExports"]==4
    else:
        assert values["gnuExports"]==(4 if name=="hash-shadow.so" or (name=="hash-split.so" and page!="4096") else 0)
assert all(set(pages)=={"4096","8192","16384","32768","65536"} for pages in observations.values())
for name in omitted:
    trial=run(lean,"--run",here/"Probe.lean",name,checked=False)
    assert trial.returncode!=0 and "string table index out of bounds" in trial.stderr
report=dict(linker=run("ld","--version").splitlines()[0],libc=run("getconf","GNU_LIBC_VERSION").strip(),
            sourceHashes={n:digest((work/n).read_bytes()) for n in guests},guests=guests,
            counts=observations,fullSHTOmissionRefused=omitted,proof=proof.splitlines())
(work/"result.json").write_text(json.dumps(report,indent=2)+"\n")
