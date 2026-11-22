"""Check six old computations against the changed default using the original source."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
OLD = json.load(gzip.open(HERE.parents[1]/'bindings.json.gz'))['modules']
NAMES = ('flagBytes','pathBytes','pathOrNeededBytes','storedMode?','preferredPathOutput','admittedStored?')

def extract(old, name):
    begin=old.index('def '+name+' (')
    end=old.find('\n\ndef ',begin+3)
    piece=old[begin:end]
    stop=re.search(r'\n(?:/--|open [\w ]+ in\n|end Patchelf.CLI)',piece)
    return piece[:stop.start()] if stop else piece

def prepare(src, dest, names=NAMES):
    file=src/'Patchelf/CLI/Flags.lean'
    assert hashlib.sha256(file.read_bytes()).hexdigest()==OLD['Patchelf.CLI.Flags']['source']
    body=file.read_text()
    chunks=['import Patchelf.CLI.Flags\nopen Patchelf Elf CLI\nnamespace Legacy']
    for i,name in enumerate(names):
        b=extract(body,name)
        if name=='admittedStored?': b='open ClassView MappedPathSet in\n'+b
        for dependency in names[:i]:
            b=re.sub(r'(?<![a-zA-Z0-9.])'+re.escape(dependency)+r'(?![a-zA-Z0-9_])','Legacy.'+dependency,b)
        chunks.append(b)
    dest.joinpath('Legacy.lean').write_text('\n\n'.join([*chunks,'end Legacy'])+'\n')

def run(sdk,parent,flat,work):
    prepare(parent,work)
    for n in ['First','EarlyDefault','OriginalEvidence']:
        shutil.copyfile(HERE/(n+'.lean'),work/(n+'.lean'))
    old=(parent/'Patchelf/CLI/PathOccurrences.lean').read_text()
    assert hashlib.sha256(old.encode()).hexdigest()==OLD['Patchelf.CLI.PathOccurrences']['source']
    body=old[old.index('def evidence ('):old.index('def Evidence.choose')].strip()
    assert body.replace('def evidence (','def original (') in (work/'OriginalEvidence.lean').read_text()
    env=os.environ|{'LEAN_PATH':str(work)+os.pathsep+str(flat),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    for n in ['Legacy','First','EarlyDefault','OriginalEvidence']:
        subprocess.run([sdk/'lean','-DmaxHeartbeats=200000','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],
                       env=env,cwd=work,check=True)
    for n in ['EarlyDefault','OriginalEvidence']:
        subprocess.run([sdk/'leanchecker','--fresh',n],env=env,cwd=work,check=True)

if __name__=='__main__':
    import tempfile
    ap=argparse.ArgumentParser()
    for p in ['sdk','enrolled_parent','shared_successor']:ap.add_argument(p,type=Path)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='role-default-') as d:
        run(a.sdk.resolve(),a.enrolled_parent.resolve(),a.shared_successor.resolve(),Path(d))
