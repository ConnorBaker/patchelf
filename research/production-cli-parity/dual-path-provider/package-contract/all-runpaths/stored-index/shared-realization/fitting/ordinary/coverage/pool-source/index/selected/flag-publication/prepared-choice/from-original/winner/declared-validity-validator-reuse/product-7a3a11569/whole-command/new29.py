"""Recover the independently elected-pool control with its original producer."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tempfile

p=argparse.ArgumentParser()
p.add_argument('--repository',required=True,type=Path)
p.add_argument('--prior',required=True,type=Path)
p.add_argument('--cases',required=True,type=Path)
a=p.parse_args();prior=a.prior.resolve();cases=a.cases.resolve()
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='671540d7e91606f62a24098aa30b87bc8998a64d108d6c86b23e89d2d594d3e3'
old=next(a.repository.resolve().glob('research/**/stored-index/wire-validity/ordinary-599/replay.py'))
wire=old.parent.parent;fixture=wire.parent.parent/'independent-readers'
helpers=runpy.run_path(str(fixture/'fixture.py'))
record=json.loads((old.parent/'results.json').read_text())['cases']['new29']
with tempfile.TemporaryDirectory(dir=cases.parent,prefix='make-new29-') as tmp:
    w=Path(tmp)
    helpers['generate'](w)
    subprocess.run([sys.executable,'-B',wire/'fixtures.py',fixture,w],cwd=w,check=True)
    headers=helpers['sections']((w/'control').read_bytes())
    _,row,dyn=headers['.dynamic'];_,_,sym=headers['.dynsym']
    b=bytearray((w/'29').read_bytes()); start,end=dyn[4],dyn[4]+dyn[5]
    slot=next(i for i in range(start,end,16) if struct.unpack_from('<Q',b,i)[0]==29)
    struct.pack_into('<I',b,row+40,sym[6]);b[slot:end]=b[slot+16:end]+bytes(16)
    src=w/'new29';src.write_bytes(b);dst=w/'new29.run'
    subprocess.run([prior,'--set-rpath','RIGIN','--output',dst,src],check=True)
    for src,expected in [(src,record['source']),(dst,record['run']['output'])]:
        assert hashlib.sha256(src.read_bytes()).hexdigest()==expected
        assert not (cases/src.name).exists()
        shutil.copy2(src,cases/src.name)
