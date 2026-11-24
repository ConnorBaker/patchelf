"""Alternate the two candidates on identical GNU input bytes and one output inode."""
import hashlib
from pathlib import Path
import statistics
import sys
import tempfile
import time
from packages import KEEP,OP,library,run

def compare(d,earlier,joined):
    z=d/"libz.so.1";out=d/"out"
    library(z,'const char *zlibVersion(void) { return "trial"; }',"-Wl,-soname,libz.so.1")
    for tool in (earlier,joined): print(tool.name,hashlib.sha256(tool.read_bytes()).hexdigest())
    for n in (0,5):
        src=d/f"source-{n}.so"
        library(src,'extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();}',
                f"-Wl,-z,lazy,--spare-dynamic-tags={n}","-L"+str(d),"-l:libz.so.1")
        for keep in (False,True):
            flags=([KEEP] if keep else [])+[OP]
            for printed in (False,True):
                args=(["--print-needed"] if printed else [])+flags+["--output",out,src]
                times=[[],[]]
                for pair in range(17):
                    snapshots=[]
                    for i in ((0,1) if pair%2==0 else (1,0)):
                        t=time.perf_counter_ns()
                        result=run([(earlier,joined)[i],*args],ok=False)
                        elapsed=(time.perf_counter_ns()-t)/1e6
                        snapshots.append((result.returncode,result.stdout,result.stderr,out.read_bytes()))
                        if pair>=2: times[i].append(elapsed)
                    assert snapshots[0]==snapshots[1] and snapshots[0][0]==0
                med=[statistics.median(t) for t in times]
                print("spare",n,"keep",keep,"print",printed,"median ms",*(round(t,3) for t in med),
                      "output",len(snapshots[0][3]))
if __name__=="__main__":
    with tempfile.TemporaryDirectory() as w:
        compare(Path(w),*(Path(x).resolve() for x in sys.argv[1:]))
