"""Replay the path writer on the separately generated native i386 source families."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

a = argparse.ArgumentParser()
for name in ['binary','qemu','sysroot','nominal','pages','packed','out']:
    a.add_argument('--'+name, type=lambda p: Path(p).resolve(), required=True)
a.add_argument('--historical-pht-refusal', action='store_true')
opt = a.parse_args()
opt.out.mkdir(exist_ok=False)
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run_guest(path):
    return subprocess.run([opt.qemu,'-L',opt.sysroot,path]).returncode
def choose(root, original, generated):
    path = root / original
    return path if path.exists() else root / generated
cases = []
for family, root, stems in [
    ('rel', opt.nominal, ['base-alias','spare-alias','base-disjoint','spare-disjoint']),
    ('pages',opt.pages,['false-negative','false-positive','both-live','neither']),
    ('relr',opt.packed,['base-alias','spare-alias','base-disjoint'])]:
    for name in stems:
        src = choose(root,name,name.replace('disjoint','separate'))
        before = digest(src)
        assert run_guest(src) == 35
        for j,request in enumerate(('xx/aaa','yy/aaa','xx/bbb')):
            dest = opt.out / f'{family}-{name}-{j}'
            cmd = subprocess.run([opt.binary,'--set-rpath',request,'--output',dest,src],capture_output=True)
            expected_error = opt.historical_pht_refusal and name == 'false-positive' and j != 0
            if expected_error:
                assert cmd.returncode != 0 and not dest.exists()
                assert b'runtime program table has conflicting page backing' in cmd.stderr
                actual = None
            else:
                assert cmd.returncode == 0, (family,name,request,cmd.stderr)
                assert subprocess.check_output([opt.binary,'--print-rpath',dest]).rstrip(b'\n') == request.encode()
                assert run_guest(dest) == 35
                actual = digest(dest)
                if j == 0:
                    assert actual == before
            assert before == digest(src)
            cases.append(dict(family=family,case=name,source=before,request=request,
                              exit=cmd.returncode,stderr=cmd.stderr.decode().strip(),output=actual,
                              guest=35 if actual else None))
print(json.dumps(dict(executable=digest(opt.binary),guest=digest(opt.qemu),
                      loader=digest(opt.sysroot/'lib/ld-linux.so.2'),cases=cases),indent=2))
