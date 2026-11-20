"""Measure matched lean --run ModeCases.lean with two coherent build wrappers."""
from pathlib import Path
from time import perf_counter_ns
from statistics import median
import hashlib,json,subprocess,sys
old,new,first,second=map(Path,sys.argv[1:])
runs=[[],[]]
def call(wrapper):
    begin=perf_counter_ns()
    p=subprocess.run([wrapper,'--run','ModeCases.lean',first,second],capture_output=True,check=True)
    elapsed=perf_counter_ns()-begin
    assert not p.stderr and p.stdout.count(b'"qualified"')==4, (p.stdout,p.stderr)
    return p.stdout,elapsed
warm=[call(w) for w in (old,new)]
assert warm[0][0]==warm[1][0]
for order in [(0,1),(1,0),(0,1),(1,0),(0,1)]:
    for i in order:
        output,elapsed=call((old,new)[i])
        assert output==warm[0][0]
        runs[i].append(elapsed)
data={'warm_ns':[v[1] for v in warm],'measured_ns':runs,'medians_ns':list(map(median,runs)),
      'inputs':[hashlib.sha256(p.read_bytes()).hexdigest() for p in (first,second)],
      'stdout':warm[0][0].decode().replace(str(first),'ORIGINAL').replace(str(second),'REORDERED'),
      'wrapperHashes':[hashlib.sha256(w.read_bytes()).hexdigest() for w in (old,new)]}
Path('modes.json').write_text(json.dumps(data,indent=2)+'\n')
print(data['medians_ns'])
