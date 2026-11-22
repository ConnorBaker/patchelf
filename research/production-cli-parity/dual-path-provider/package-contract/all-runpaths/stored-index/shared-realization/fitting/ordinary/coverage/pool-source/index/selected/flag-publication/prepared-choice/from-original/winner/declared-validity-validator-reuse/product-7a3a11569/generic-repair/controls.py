"""Regenerate the version-placement aliases and compare complete files/errors."""
from pathlib import Path
import hashlib
import os
import subprocess
import struct
import tarfile

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inputs(s,repo):
    fixtures=repo/'research/production-cli-parity/runtime-path-stop/version-symbol-association'
    with tarfile.open(fixtures/'recorded-files.tar.gz') as archive:
        member=next(m for m in archive.getmembers() if Path(m.name).name=='source.so')
        (s/'plain').write_bytes(archive.extractfile(member).read())
    subprocess.run(['python3',fixtures/'alias-source.py',s/'plain',s/'alias'],check=True)
    subprocess.run(['python3',fixtures/'object-owned-tail/sources.py',s/'alias',s/'owned'],check=True)
    return s/'owned/declared'

def pointer(path):
    data=path.read_bytes()
    ph=struct.unpack_from('<Q',data,32)[0]
    stride,count=struct.unpack_from('<HH',data,54)
    headers=[struct.unpack_from('<II6Q',data,ph+i*stride) for i in range(count)]
    p,=[p for p in headers if p[0]==2]
    for i in range(p[2],p[2]+p[5],16):
        tag,value=struct.unpack_from('<2Q',data,i)
        if tag==0:break
        if tag==0x6ffffff0:return hex(value)
    raise ValueError('no registered DT_VERSYM')

def finite(kind,stage,sdk,work,data,here):
    env=os.environ|{'LEAN_PATH':str(stage)}
    ctrl=here/'Cases.lean'
    if kind=='direct':
        old='let repaired := PathOccurrences.repairVersion src roles raw false'
        new='let repaired := fun b => (PathOccurrences.repairVersion src roles raw false b).map Subtype.val'
        ctrl=work/'DirectCases.lean'
        ctrl.write_text((here/'Cases.lean').read_text().replace(old,new))
    cases={}
    for name in ['tail-equal','tail-different','pointer-different']:
        src=data/(name+'.so')
        dest=work/(kind+'-out')/name
        dest.mkdir(parents=True)
        log=subprocess.check_output([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','--run',ctrl,src,dest],env=env,text=True)
        outputs={f.name:{'sha256':sha(f),'DT_VERSYM':pointer(f)} for f in sorted(dest.iterdir())}
        cases[name]={'source':sha(src),'originalDT_VERSYM':pointer(src),'statuses':log.strip().splitlines(),'files':outputs}
    return cases
