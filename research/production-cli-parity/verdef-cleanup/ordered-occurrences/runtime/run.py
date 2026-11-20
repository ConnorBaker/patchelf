"""Interleaved native reader, allocator and end-to-end path edit trials."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess

ap=argparse.ArgumentParser(description=__doc__)
for key in ("old","new","old-cli","new-cli","fixtures","ordinary","out"):
    ap.add_argument("--"+key,type=Path,required=True)
ap.add_argument("--cpu",type=int,required=True)
a=ap.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
os.sched_setaffinity(0,{a.cpu})
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
bins={"original":(a.old,a.old_cli),"ordered":(a.new,a.new_cli)}
metadata=json.loads((a.fixtures/"fixtures.json").read_text())
result={"cpu":a.cpu,"fixtures":metadata,"binary_sha256":{role:{b:digest(d/b) for b in ("time","alloc")}|{"cli":digest(c)} for role,(d,c) in bins.items()},"trials":{}}
for source,reps in [(a.ordinary,2400),(a.fixtures/"chain-128.so",1400),(a.fixtures/"chain-1024.so",300)]:
    case=source.name
    h=digest(source)
    rows=[]
    for n in range(8):
        roles=list(bins) if n%2==0 else list(reversed(bins))
        for role in roles:
            b,cli=bins[role]
            def read(mode):
                got=subprocess.check_output([b/mode,source,str(reps)],text=True)
                mem,t=got.splitlines()
                calls,volume,small,svolume=map(int,mem.split())
                ns,checksum=map(int,t.split())
                return ns,checksum,{"mi_malloc_calls":calls,"mi_malloc_bytes":volume,"mi_malloc_small_calls":small,"mi_malloc_small_bytes":svolume}
            ns,chk,_=read("time")
            _,achk,alloc=read("alloc")
            assert chk==achk
            target=a.out/f"{case}-{n}-{role}.so"
            # Every invocation gets a fresh output. /usr/bin/time waits for the child
            # and supplies private elapsed wall time/max RSS. Elapsed uses a finer
            # external clock because time's %e is rounded to hundredths of a second.
            import time
            start=time.monotonic_ns()
            proc=subprocess.run(["/usr/bin/time","-f","%M",cli,"--set-rpath","/new","--output",target,source],text=True,capture_output=True,check=True)
            elapsed=time.monotonic_ns()-start
            rows.append({"trial":n,"role":role,"reader_ns":ns,"checksum":chk,"allocation":alloc,
                         "cli_wall_ns":elapsed,"cli_peak_kib":int(proc.stderr.strip()),"target":digest(target)})
    assert h==digest(source)
    assert len({(r["checksum"],r["target"]) for r in rows})==1
    rs={r:sorted((x for x in rows if x["role"]==r),key=lambda x:x["trial"]) for r in bins}
    summary={}
    for field in ("reader_ns","cli_wall_ns"):
        differences=[(o[field]/b[field]-1)*100 for b,o in zip(rs["original"],rs["ordered"])]
        summary[field]={"median_pct_paired":statistics.median(differences),"min_pct":min(differences),"max_pct":max(differences),
                        "median_by_role":{r:statistics.median([x[field] for x in subset]) for r,subset in rs.items()}}
    diffs={k:(rs["ordered"][0]["allocation"][k]-rs["original"][0]["allocation"][k])/reps for k in rs["ordered"][0]["allocation"]}
    assert all(len({tuple(r["allocation"].values()) for r in rr})==1 for rr in rs.values())
    result["trials"][case]={"source":h,"repetitions":reps,"pairs":rows,"allocation_delta_per_reader":diffs,"summary":summary}
(a.out/"results.json").write_text(json.dumps(result,indent=2)+"\n")
