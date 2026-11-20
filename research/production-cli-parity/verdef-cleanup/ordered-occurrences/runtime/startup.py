"""Discriminate startup and no-VERDEF command cost from actual path-edit timing."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import time

ap=argparse.ArgumentParser(description=__doc__)
for name in ("old","new","reader-results","outputs","out"):
    ap.add_argument("--"+name,type=Path,required=True)
ap.add_argument("--cpu",type=int,required=True)
a=ap.parse_args()
os.sched_setaffinity(0,{a.cpu})
runs=json.loads(a.reader_results.read_text())["trials"]
out={}
for case,block in runs.items():
    paths=[a.outputs/f"{case}-0-{r}.so" for r in ["original","ordered"]]
    flags=[]
    for obj in paths:
        link=ctypes.CDLL(str(obj))
        fn=ctypes.CDLL(None).dlvsym
        fn.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p];fn.restype=ctypes.c_void_p
        addr=fn(link._handle,b"example",b"LIBEXAMPLE_1.0" if case=="ordinary.so" else b"NODE_0000")
        assert addr and ctypes.CFUNCTYPE(ctypes.c_int)(addr)()==42
        assert "[/new]" in subprocess.check_output(["readelf","-d",obj],text=True)
        flags.append({"output":hashlib.sha256(obj.read_bytes()).hexdigest(),"versioned_result":42,"RUNPATH":"/new"})
    out[case]={"outputs":flags}
control={}
for operation,argv in [("startup",["--version"]),("print",["--print-rpath",paths[0]])]:
    records=[]
    for i in range(17):
        times={}
        for role,b in (([("original",a.old),("ordered",a.new)]) if i%2==0 else [("ordered",a.new),("original",a.old)]):
            t=time.monotonic_ns()
            proc=subprocess.run([b,*argv],capture_output=True,check=True)
            times[role]=time.monotonic_ns()-t
        if i>0:records.append(times)
    diffs=[(r["ordered"]/r["original"]-1)*100 for r in records]
    control[operation]={"pairs":records,"median_paired_pct":statistics.median(diffs),"min":min(diffs),"max":max(diffs)}
with a.out.open("x") as f:
    json.dump({"native":out,"controls":control},f,indent=2);f.write("\n")
