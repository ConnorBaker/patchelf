#!/usr/bin/python3
"""Compare two ordinary editors on each original supplied by upstream property-rewrite.sh."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

original = Path(sys.argv[-1])
before = original.read_bytes()
mode = original.stat().st_mode
outcomes = []
for tool in (os.environ['OLDER_EDITOR'], os.environ['NEWER_EDITOR']):
    original.write_bytes(before)
    original.chmod(mode)
    edit = subprocess.run([tool, *sys.argv[1:]], capture_output=True)
    b = original.read_bytes()
    if not edit.returncode and not sys.argv[1].startswith('--print'):
        guest = subprocess.run([original], cwd='/', env=dict(os.environ, LD_LIBRARY_PATH=str(original.parent),
                               LD_BIND_NOW='1', LD_WARN='1'), capture_output=True, timeout=10)
        assert (guest.returncode,guest.stdout,guest.stderr)==(0,b'42',b''), (sys.argv[1],tool,guest)
    outcomes.append((edit.returncode,edit.stdout,edit.stderr,b,original.stat().st_mode))
old,new = outcomes
row = [sys.argv[1], hashlib.sha256(before).hexdigest(), old[:3]==new[:3], old[4]==new[4],
       *[hashlib.sha256(o[3]).hexdigest() for o in outcomes], old[0],new[0]]
with open(os.environ['PAIR_TRACE'],'a') as f:
    print(json.dumps(row),file=f)
original.write_bytes(old[3])
original.chmod(old[4])
sys.stdout.buffer.write(old[1])
sys.stderr.buffer.write(old[2])
sys.exit(old[0])
