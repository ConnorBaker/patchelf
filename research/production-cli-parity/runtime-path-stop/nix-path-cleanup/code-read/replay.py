"""Build both stripped DSOs with GNU ld and observe the executing accessor in fresh processes."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

here=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for k in ("cpp","eff4","d8a","lean","scanner","store_path","work"):
    p.add_argument(k,type=Path)
a=p.parse_args()
a.work.mkdir(exist_ok=True)
assert not any(a.work.iterdir())
old=str(a.store_path)+"/path"
key=a.store_path.name.split("-")[0]
assert len(key)==32
def run(*args):
    return subprocess.check_output(args,cwd=a.work,text=True).strip()
def locate_pool(data):
    at=struct.unpack_from("<Q",data,40)[0]
    stride,n=struct.unpack_from("<HH",data,58)
    rows=[struct.unpack_from("<IIQQQQIIQQ",data,at+i*stride) for i in range(n)]
    sym=next(r for r in rows if r[1]==11)
    return rows[sym[6]][4:6]
results={}
for kind in ("pool","independent"):
    asm=(here/"read-hash.s").read_text()
    if kind=="independent":
        asm+='\n.section .rodata,"a"\nreference:\n.ascii "'+key+'"\n'
    (a.work/"source.s").write_text(asm)
    run("as","-o","source.o","source.s")
    def link(name,*extra):
        run("ld","-s","-shared","--hash-style=gnu","-soname","$ORIGIN/new","-rpath",old,
            *extra,"source.o","-o",name)
    src=a.work/(kind+".so")
    if kind=="pool":
        link(src,"--defsym=reference=ADDR(.dynstr)")
        data=src.read_bytes()
        pos,n=locate_pool(data)
        delta=data.index(key.encode(),pos,pos+n)-pos
        link(src,"--defsym=reference=ADDR(.dynstr)+"+str(delta))
    else:
        link(src)
    report={}
    for role,editor in (("source",None),("upstream",a.cpp),("eff4",a.eff4),("d8a",a.d8a),("807",None)):
        obj=src
        if role!="source":
            obj=a.work/(kind+"-"+role+".so")
            if role=="807":
                run(a.lean,"--run",here/"Emit.lean",src,obj)
            else:
                run(editor,"--set-rpath","$ORIGIN/new","--output",obj,src)
            assert run(a.cpp,"--print-rpath",obj)=="$ORIGIN/new"
        value=bytes.fromhex(run(sys.executable,here/"reader.py",obj))
        scanned=bool(run(a.scanner,obj,a.store_path.name))
        expect=kind=="independent" or role in ("source","d8a")
        assert value == (key.encode() if expect else b"\0"+31*b"X")
        assert scanned==expect
        report[role]={"accessor_hex":value.hex(),"nix_reference":scanned}
    results[kind]=report
print(json.dumps(results,indent=2,sort_keys=True))
