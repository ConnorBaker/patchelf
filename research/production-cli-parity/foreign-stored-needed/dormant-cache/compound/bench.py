"""Compare cache invalidation with public path update against the materialized two-command sequence."""
import argparse, hashlib, json, os, random, statistics, subprocess, tempfile, time
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
for k in ("candidate","previous","drop","ordinary","overlap","oracle"):p.add_argument("--"+k,type=Path,required=True)
p.add_argument("--path",required=True);p.add_argument("--repetitions",type=int,default=31);args=p.parse_args()
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
cpu=max(os.sched_getaffinity(0));os.sched_setaffinity(0,{cpu})
res={"cpu":cpu,"repetitions":args.repetitions,"bins":{k:digest(getattr(args,k)) for k in ("candidate","previous","drop","oracle")},"cases":{}}
with tempfile.TemporaryDirectory() as tmp:
    wd=Path(tmp);out=wd/"out";mid=wd/"separate"; order=random.Random(2934)
    for kind in ("ordinary","overlap"):
        src=getattr(args,kind); initial=digest(src); seq=[args.candidate,"--set-rpath",args.path,"--output",out,mid]
        def one(exe):return [exe,"--set-rpath",args.path,"--output",out,src]
        jobs={"joined":[one(args.candidate)],"previous":[one(args.previous)],"C":[one(args.oracle)],"split":[[args.drop,src,mid],seq]}
        samples={k:[] for k in jobs};outputs={};status={}
        for i in range(args.repetitions+3):
            keys=list(jobs);order.shuffle(keys)
            for k in keys:
                out.write_bytes(b"old destination")
                start=time.perf_counter_ns()
                for cmd in jobs[k]:
                    rc=subprocess.run(cmd,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode
                    if rc:break
                elapsed=time.perf_counter_ns()-start
                assert rc==(1 if k=="previous" and kind=="overlap" else 0),(kind,k,rc)
                if i>=3:samples[k].append(elapsed)
                h=digest(out);assert h==outputs.setdefault(k,h)
                status[k]=rc
        assert outputs["joined"]==outputs["split"]
        assert digest(src)==initial
        res["cases"][kind]={"input":initial,"results":{k:{"raw_ns":t,"median_ms":statistics.median(t)/1e6,
            "exit":status[k],"output":outputs[k]} for k,t in samples.items()}}
print(json.dumps(res,indent=2))
