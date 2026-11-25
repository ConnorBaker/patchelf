"""Count successful source constructions, full candidate files and projected read windows."""
import json
import re
import statistics
import time
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import runpy
reference=runpy.run_path(str(Path(__file__).resolve().with_name("replay.py")))
fixtures,run,digest,HERE,h=(reference[k] for k in ("fixtures","run","digest","HERE","h"))


def measure(w, bins):
    cases=fixtures(w)
    expected=json.loads((HERE/"native.json").read_text())["cases"]
    results={}
    for name,(filename,path) in cases.items():
        inputs=["--print-rpath","--set-rpath",path,"--output",w/"out",w/filename]
        def invoke(tool):
            (w/"out").write_bytes(b"untouched destination")
            tic=time.perf_counter_ns()
            proc=run(tool,*inputs,check=False)
            elapsed=time.perf_counter_ns()-tic
            assert (proc.stdout,proc.returncode,digest(w/"out")) == (b"\n",expected[name]["status"],expected[name]["destination"]),name
            return proc.stderr.decode(), elapsed/1e6
        rows={}
        for mode in ("projected","render"):
            log,_=invoke(bins/(mode+"-metrics"))
            def lines(key):
                return [[int(v) for v in m.split()] for m in re.findall(rf"^{key} ([0-9 ]+)$",log,re.M)]
            [[least,room]]=lines("LIMITS")
            attempts=lines("GAP"); built=lines("RESOURCE")
            finish=lines("CALLBACK_FINISH")
            assert len(finish) == int(expected[name]["status"] == 0)
            assert [row[0] for row in attempts] == list(range(least,(attempts[-1][0]+1) if attempts else least,8))
            renders=len(finish)+(0 if mode=="projected" else len(built))
            input_size=(w/filename).stat().st_size
            phdr=h["directory"]((w/filename).read_bytes())[2]
            dyn,=[p for _,p in phdr if p[0]==2]
            load,=[p for _,p in phdr if p[0]==1 and p[3]<=dyn[3]<p[3]+p[6]]
            alignment=max(65536,load[7])
            size=(input_size+alignment-1)//alignment*alignment+load[2]+load[5]-load[2]//alignment*alignment
            assert all(f[0]==size for f in finish)
            rows[mode]=dict(minimum=least,upper_bound=room,geometry=len(attempts),resources=len(built),
                            full_images=renders,logical_full_image_bytes=size*renders,selected=finish!=[])
            if mode=="projected":
                for key in ["SOURCE","PROJECTED"]:
                    accesses=lines(key)
                    rows[mode][key.lower()+"_reads"]=len(accesses)
                    rows[mode][key.lower()+"_bytes"]=sum(v for v, in accesses)
        times={k:[] for k in rows}
        for i in range(5):
            for k in list(rows)[::(-1 if i%2 else 1)]: times[k].append(round(invoke(bins/k)[1],3))
        for k in rows: rows[k]["median_ms"]=statistics.median(times[k]); rows[k]["times_ms"]=times[k]
        results[name]=rows
    return dict(subjects={n:digest(bins/n) for n in ("projected","render","projected-metrics","render-metrics")},cases=results)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="patchelf-gap-cost-") as scratch:
        print(json.dumps(measure(Path(scratch),Path(sys.argv[1]).resolve()),indent=2))
