"""Compare end-to-end normal processes in alternating executable order; verify every output and diagnostic."""
import argparse, hashlib, json, os, statistics, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['old','new','versions','cycles','objects','sysroot','work']:
    p.add_argument('--'+n,type=Path,required=True)
p.add_argument('--rounds', type=int, default=10)
a=p.parse_args()
a.work.mkdir(exist_ok=False)
rename=['--replace-needed','libchoice.so','other.so']
cases=[
 ('versioned',a.versions/'count-one',rename),
 ('stored',a.versions/'absent',rename),
 ('cycle',a.cycles/'count-one',rename+['--replace-needed','other.so','libchoice.so']),
 ('spelling',a.objects/'shadow-object',rename),
 ('no-match',a.versions/'count-one',['--replace-needed','inactive.so','x']),
 ('identity',a.versions/'count-one',['--replace-needed','libchoice.so','libchoice.so']),
 ('libc-no-match',a.sysroot/'lib/libc.so.6',['--replace-needed','inactive.so','x']),
 ('libc-identity',a.sysroot/'lib/libc.so.6',['--replace-needed','ld-linux.so.2','ld-linux.so.2']),
 ('unavailable',a.cycles/'count-one',rename+['--replace-needed','other.so','long-unavailable-provider-name.so'])]
results={}
for name,src,opts in cases:
    dest=a.work/'output'
    times=[[],[]]
    expected=None
    source=hashlib.sha256(src.read_bytes()).hexdigest()
    for i in range(a.rounds+2):
        for idx in ([0,1] if i%2 else [1,0]):
            dest.write_bytes(b'pre-existing destination')
            start=time.monotonic_ns()
            r=subprocess.run([[a.old,a.new][idx],*opts,'--output',dest,src],capture_output=True)
            elapsed=time.monotonic_ns()-start
            observed=(r.returncode,r.stdout.hex(),r.stderr.hex(),hashlib.sha256(dest.read_bytes()).hexdigest())
            if expected is None: expected=observed
            assert expected==observed,(name,idx,expected,observed)
            if i>=2: times[idx].append(elapsed)
    assert hashlib.sha256(src.read_bytes()).hexdigest()==source
    results[name]=dict(input=source,code=expected[0],stdout=expected[1],stderr=expected[2],output=expected[3],
                       median_ms=[round(statistics.median(t)/1e6,3) for t in times],ns=times)
print(json.dumps(results,indent=2))
