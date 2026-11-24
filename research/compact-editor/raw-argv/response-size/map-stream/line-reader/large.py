"""Measure complete CLI for input and publication separately against the same synthetic package."""
import hashlib
from pathlib import Path
import resource
import statistics
import sys
import tempfile
import time
from streams import lookup, package, run

def cost(cmd):
    def child_seconds():
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        return usage.ru_utime + usage.ru_stime
    cpu = child_seconds()
    start = time.monotonic_ns()
    run(*cmd, check=True)
    return (time.monotonic_ns()-start)/1000000, (child_seconds()-cpu)*1000

with tempfile.TemporaryDirectory() as folder:
    d = Path(folder)
    obj, out, mapping = (d/k for k in ('lib.so','edited.so','names.map'))
    package(obj, b'old_api')
    keys = [f'package_export_{i:06d}'.encode() for i in range(50000)]
    names = b''.join(k+b' '+k+b'\n' for k in keys)+b'old_api new_api\n'
    mapping.write_bytes(names)
    print(len(keys)+1, len(names),hashlib.sha256(names).hexdigest(), flush=True)
    programs = list(zip(['upstream','previous','byte','getline','ifstream'],sys.argv[1:],strict=True))
    for note, rest in [('parse',['--version']), ('publish',['--output',out,obj])]:
        timings = {label:[] for label,_ in programs}
        for i in range(8):
            rotation = i % len(programs)
            for label, program in programs[rotation:]+programs[:rotation]:
                core = [Path(program).resolve(),'--rename-dynamic-symbols',mapping]
                timings[label].append(cost(core+rest))
                if note=='publish':
                    assert lookup(out,[b'old_api',b'new_api']) == [None,73]
        for label, samples in timings.items():
            wall, cpu = zip(*samples[1:])
            print(label,note,'wall_ms',round(statistics.median(wall),2),
                  'cpu_ms',round(statistics.median(cpu),2), 'wall_samples',
                  [round(t,2) for t in wall],flush=True)
