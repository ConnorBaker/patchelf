"""Observe the original linked VAs in a fresh glibc link map for each file."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

POINTS = [('libdl.so.2',0x20008,8),('libz.so.1.3',0x300a0,8),('libzstd.so.1.5.5',0xb0068,40)]

def collect(package, strict=True):
    rows = {}
    for name, address, size in POINTS:
        for ext in (['src','d111','whole'] if strict else ['src','d111']):
            p = package / 'bin' / (name+'.'+ext)
            actual = subprocess.check_output([sys.executable,'-IS',Path(__file__).with_name('open-image.py'),
                                              p,str(address),str(size)],text=True).strip()
            rows[p.name] = dict(sha=hashlib.sha256(p.read_bytes()).hexdigest(),va=address,size=size,hex=actual)
    return rows

if __name__=='__main__':
    print(json.dumps(collect(Path(sys.argv[1]).resolve()),indent=2))
