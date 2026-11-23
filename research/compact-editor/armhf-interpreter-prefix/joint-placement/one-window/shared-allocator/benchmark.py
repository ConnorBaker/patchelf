"""Compare complete ordinary SET time on a long interpreter with disjoint old byte readers."""
from pathlib import Path
from statistics import median
from time import perf_counter
import hashlib
import json
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
s = runpy.run_path(str(HERE.parent/"subscriptions.py"))
Elf = s["E"]


def test(work, selected, editors):
    base = s["here"].parents[4] / "tests/no-rpath-prebuild/no-rpath-i386"
    # Every component can occur on a normal filesystem; the complete pathname fits Linux's interpreter limit.
    old = b"/lib/"+(b"k"*118+b"/")*32+b"ld.so.2"
    target = b"/lib/ld-linux.so.2"
    orig,issued = work/"original",work/"issued"
    subprocess.run([selected,"--set-interpreter",old,"--output",orig,base],check=True)
    source=orig.read_bytes()
    e=Elf(source)
    row,interp=e.section(b".interp")
    idx,tab=e.section(b".symtab")
    assert Elf(source).interp()==old
    st=source[tab[4]:tab[4]+tab[5]]
    results={}
    for n in [0,1,256,1024]:
        enrolled=[20+3*i for i in range(n)]
        raw=bytearray(source)
        # Original locals/globals and their order are retained; new absolute objects are globals.
        struct.pack_into("<II",raw,idx+16,len(raw),len(st)+16*n)
        raw+=st
        for j in enrolled:
            raw+=struct.pack("<IIIBBH",0,interp[3]+j,1,0x11,0,0xfff1)
        orig.write_bytes(raw)
        results[n]={}
        baseline=None
        for name,tool in editors.items():
            elapsed=[]
            for _ in range(5):
                start=perf_counter()
                r=subprocess.run([tool,"--set-interpreter",target,"--output",issued,orig],capture_output=True)
                elapsed.append(perf_counter()-start)
                assert r.returncode==0,r.stderr
            emitted=issued.read_bytes()
            assert Elf(emitted).interp()==target
            assert all(emitted[interp[4]+j]==old[j] for j in enrolled)
            if baseline is None: baseline=emitted
            else: assert baseline==emitted
            results[n][name]=dict(actual_ms=round(median(elapsed)*1000,2),samples_ms=[round(x*1000,2) for x in elapsed],
                                  bytes=len(emitted),sha256=hashlib.sha256(emitted).hexdigest())
    return {"old_length":len(old),"editor_sha256":{n:hashlib.sha256(f.read_bytes()).hexdigest() for n,f in editors.items()},
            "cases":results}

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(test(Path(temp),Path(sys.argv[1]).resolve(),{Path(t).name:Path(t).resolve() for t in sys.argv[2:]}),indent=2))
