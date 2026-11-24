"""Time both ordinary executables and verify the libc through its system loader."""
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile
import time

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def bench(binaries, libc, rounds=12):
    loader = next(Path('/lib').glob('ld-linux-*.so.*'), None)
    if loader is None:
        loader = next(libc.parent.glob('ld-linux-*.so.*'))
    edits = {'flags': ['--no-default-lib'], 'version': ['--clear-symbol-version', 'getpid']}
    result = {}
    with tempfile.TemporaryDirectory(prefix='field-codec-benchmark-') as tmp:
        root = Path(tmp)
        for name, argv in edits.items():
            times = [[] for _ in binaries]
            outputs = []
            for i in range(len(binaries)):
                d = root / (name + str(i))
                d.mkdir()
                outputs.append(d / 'libc.so.6')
            for r in range(rounds+1):
                for j in range(len(binaries)):
                    i = ((-j if r % 2 else j) + r) % len(binaries)
                    start = time.perf_counter()
                    p = subprocess.run([binaries[i], *argv, '--output', outputs[i], libc], capture_output=True, check=True)
                    elapsed = time.perf_counter() - start
                    assert p.stdout == p.stderr == b''
                    if r: times[i].append(round(elapsed * 1000, 3))
            out = outputs[0]
            assert out.read_bytes() != libc.read_bytes()
            assert all(path.read_bytes() == out.read_bytes() for path in outputs)
            listing = subprocess.check_output([loader, '--library-path', out.parent, '--list', '/bin/sh'], text=True)
            assert str(out) in listing
            assert subprocess.check_output([loader,'--library-path',out.parent,'/bin/sh','-c','echo libc-loaded']) == b'libc-loaded\n'
            if name == 'flags':
                rows = subprocess.check_output(['readelf','--dynamic',out],text=True)
                assert 'NODEFLIB' in rows
            else:
                cmd = ['readelf','--dyn-syms','--wide']
                pat = re.compile(r'\bgetpid(@@[^ ]+)?$', re.M)
                assert pat.search(subprocess.check_output([*cmd,libc], text=True))[1]
                assert pat.search(subprocess.check_output([*cmd,out], text=True))[1] is None
            result[name] = {'sha256':digest(out),'samples_ms':times,'median_ms':[statistics.median(t) for t in times]}
    return {'binaries':[{'sha256':digest(p),'bytes':p.stat().st_size} for p in binaries],
            'libc':{'file':str(libc),'sha256':digest(libc)},'edits':result}

if __name__ == '__main__':
    print(json.dumps(bench([Path(p).resolve() for p in sys.argv[1:-1]],Path(sys.argv[-1]).resolve()),indent=2))
