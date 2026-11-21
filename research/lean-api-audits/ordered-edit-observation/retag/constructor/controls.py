"""Compare source construction, ordinary SET, pinned C++ and publication failures."""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
work, cpp = map(Path, sys.argv[1:])
work.mkdir(exist_ok=True)
subprocess.run([sys.executable, here.parent/'replay.py', work, cpp], capture_output=True, check=True)
cases = [(k, '$ORIGIN/a') for k in ('distinct', 'same', 'shared')]
cases += [(k, 'old') for k in ('package-separate', 'package-shared')]
base = (work/'package-separate').read_bytes()
pht, = struct.unpack_from('<Q', base, 32)
phsize, phcount = struct.unpack_from('<HH', base, 54)
for i in range(phcount):
    at = pht + i * phsize
    kind, flags = struct.unpack_from('<II', base, at)
    if kind != 1:
        continue
    image = bytearray(base)
    va, pa = struct.unpack_from('<QQ', image, at+16)
    struct.pack_into('<QQ', image, at+16, va+1, pa+1)
    name = f'load-{i}-{flags}'
    (work/name).write_bytes(image)
    cases.append((name, 'old'))
sh, = struct.unpack_from('<Q', base, 40)
shsize, = struct.unpack_from('<H', base, 58)
for name, at, value in [('comment-overlap',sh+13*shsize+24,0xfed0),
                        ('load-align',pht+phsize+48,0x100000)]:
    image = bytearray(base)
    struct.pack_into('<Q', image, at, value)
    (work/name).write_bytes(image)
    cases.append((name, 'old'))
cases.append(('package-separate', 'different'))
report = []
digest = lambda data: hashlib.sha256(data).hexdigest()
for ix, (name, spelling) in enumerate(cases):
    inp, proof, ordinary = work/name, work/f'{ix}.constructed', work/f'{ix}.ordinary'
    sentinel = b'untouched destination'
    ordinary.write_bytes(sentinel)
    r = subprocess.run([Path(os.environ['SDK'])/'bin/lean','-DwarningAsError=true','--run',
                        here/'Probe.lean',inp,spelling,proof,ordinary], capture_output=True, check=True)
    data = ordinary.read_bytes()
    cpp_out = work/f'{ix}.upstream'
    up = subprocess.run([cpp, '--force-rpath','--set-rpath', spelling,'--output', cpp_out,inp], capture_output=True)
    row = dict(case=name, spelling=spelling, input=digest(inp.read_bytes()), constructed=digest(proof.read_bytes()) if proof.exists() else None,
               status=r.stdout.decode().strip(), error=r.stderr.decode().strip(), ordinary=digest(data) if data!=sentinel else None,
               upstream=digest(cpp_out.read_bytes()) if up.returncode == 0 else None)
    if ix < 5:
        assert row['constructed'] == row['ordinary'] == row['upstream'] and row['constructed']
    report.append(row)
assert any(r['constructed'] and r['ordinary'] is None for r in report)
assert any(r['ordinary'] and r['constructed'] is None for r in report)
print(json.dumps(report, indent=2))
