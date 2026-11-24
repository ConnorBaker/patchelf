"""End-to-end file invocation on the pinned AArch64 distribution C++ library."""
from pathlib import Path
import statistics
import subprocess
import sys
import time

d = Path(sys.argv[1])
sys.path.insert(0, str(d/'editor/tests'))
from comparison import sections

def gnu_buckets(file):
    raw = file.read_bytes()
    row = next(s for s in sections(raw)[2] if s[1] == 0x6ffffff6)
    return int.from_bytes(raw[row[4]:row[4]+4], 'little')

src = Path('/usr/lib/aarch64-linux-gnu/libstdc++.so.6.0.33')
tools = [d/'selected', d/'editor/.lake/build/bin/patchelf']
for name, wanted in [('fresh_same_bucket_5983', 2044), ('fresh_range_error_destructor', 1)]:
    mapping = d/'bench-map'
    mapping.write_text('_ZNSt11range_errorD1Ev ' + name + '\n')
    samples = [[], []]
    for j in range(6):
        for i in ([0,1] if j%2 == 0 else [1,0]):
            start = time.perf_counter()
            subprocess.run([tools[i], '--rename-dynamic-symbols', mapping, '--output', d/f'bench-{i}', src],
                           check=True, capture_output=True)
            samples[i].append(time.perf_counter() - start)
    assert (d/'bench-0').read_bytes() == (d/'bench-1').read_bytes()
    assert gnu_buckets(src) == 2044 and gnu_buckets(d/'bench-0') == wanted
    print(name, 'buckets', wanted, 'seconds', [[round(x,4) for x in row] for row in samples],
          'median', [round(statistics.median(row[1:]),4) for row in samples], flush=True)
