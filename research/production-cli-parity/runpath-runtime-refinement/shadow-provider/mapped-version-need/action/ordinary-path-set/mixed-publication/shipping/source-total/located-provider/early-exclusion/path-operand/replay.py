"""Verify the four changed command-proof modules and run ordinary 87a argument controls."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

here=Path(__file__).resolve().parent
prior=here.parents[1]
sys.dont_write_bytecode=True
sys.path.insert(0,str(prior))
from fixtures import originals
p=argparse.ArgumentParser(description=__doc__)
for k in ['repo','sdk','lower']: p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--built',type=Path,help='Verify bound compiled four-module successor instead of compiling it')
p.add_argument('--guest',type=Path,nargs=2,metavar=('QEMU','LOADER'))
a=p.parse_args()
sdk=a.sdk.resolve()
read=lambda p:json.loads(gzip.decompress(p.read_bytes()))
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
rows=read(here/'bindings.json.gz')
old=read(here.parent/'public-ledger.gz')
leaves=['ShippingPublic','PublicAction','ChangedCommand','OriginalCommand']
assert set(old)==set(rows)
with tempfile.TemporaryDirectory(prefix='mixed-request-') as temp:
    w=Path(temp).resolve()
    env=dict(os.environ,LEAN_PATH=str(w),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    for k,r in rows.items():
        f=Path(*k.split('.')).with_suffix('.lean')
        dst=w/f; dst.parent.mkdir(exist_ok=True,parents=True)
        if k in leaves:
            shutil.copyfile(prior/f,dst)
            assert h(dst)==old[k]['source']
        else:
            src=a.lower/f
            assert old[k]==r and h(src)==r['source'] and h(src.with_suffix('.olean'))==r['artifact'],k
            for ext in ['.lean','.olean','.ir','.olean.private','.olean.server']:
                donor=src.with_suffix(ext)
                if donor.is_file():dst.with_suffix(ext).symlink_to(donor.resolve())
    subprocess.run(['patch','-s','-p1','-i',here/'operand.patch'],cwd=w,check=True)
    for k in leaves:
        assert h(w/(k+'.lean'))==rows[k]['source']
        if a.built:
            for ext in ['.olean','.ir','.olean.private','.olean.server']:
                src=a.built/(k+ext)
                if src.is_file():shutil.copyfile(src,w/(k+ext))
        else:
            subprocess.run([sdk/'lean','-DwarningAsError=true','-o',k+'.olean',k+'.lean'],cwd=w,env=env,check=True)
        assert h(w/(k+'.olean'))==rows[k]['artifact'],k
    for k,r in rows.items():
        f=Path(*k.split('.')).with_suffix('.lean')
        result=subprocess.check_output([sdk/'lean','--deps',f],cwd=w,env=env,text=True)
        deps={'.'.join(Path(i).relative_to(w).with_suffix('').parts) for i in result.splitlines() if Path(i).is_relative_to(w)}
        assert deps==set(r['deps']) and all(rows[d]['artifact']==r['deps'][d] for d in deps),k
    subprocess.run([sdk/'leanchecker','OriginalCommand'],cwd=w,env=env,check=True)
    kit='research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/independent/versym-inputs.tar.gz'
    raw=subprocess.check_output(['git','-C',a.repo,'show','7cbfc816fe0e4441d53f39149a01c780f62cddaf:'+kit])
    with tarfile.open(fileobj=io.BytesIO(raw)) as archive:
        for name in ['one','old.so','both.so']:(w/name).write_bytes(archive.extractfile(name).read())
    originals((w/'one').read_bytes(),w)
    shutil.copyfile(here/'Operands.lean',w/'Operands.lean')
    log=subprocess.run([sdk/'lean','-DwarningAsError=true','Operands.lean'],cwd=w,env=env,check=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    assert log.stdout==(here/'operands.log').read_text(),log.stdout
    for file,expected in json.loads((here/'outputs.json').read_text()).items():assert h(w/file)==expected,file
    if a.guest:
        guests=subprocess.check_output([sys.executable,here/'guest.py',*[i.resolve() for i in a.guest],w,w],text=True)
        assert guests==(here/'guest.log').read_text(),guests
    print('Verified 221 source and interface hashes, 466 direct compiler bindings, public kernel, and nine command controls.')
