"""Check the named-window comparison at both editions; verify loader registration and old admissions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory, TemporaryFile
from archive_models import BASE, modules
from packages import make

HERE=Path(__file__).resolve().parent
REPO=Path(sp.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
RECEIPT=json.loads((HERE/'receipt.json').read_text())

def run(*argv,**kw):
    return sp.run(argv,check=True,**kw)

def audit(d, trial, work):
    d.mkdir()
    with TemporaryFile() as tar:
        run('git','-C',REPO,'archive',BASE,'editor',stdout=tar)
        tar.seek(0);run('tar','-x','-C',d,stdin=tar)
    if trial: run('git','apply',HERE/'named.patch',cwd=d)
    proof=d/'editor/proofs'
    b=proof/'.lake/packages/batteries';b.parent.mkdir(parents=True)
    run('git','clone','--quiet','--shared',REPO/'editor/proofs/.lake/packages/batteries',b,cwd=d)
    run('git','-C',b,'checkout','--detach','--quiet','4af7237d146261353907b06a01b6f3fc06cfa067')
    if not trial:
        run('lake','build','patchelf',cwd=d/'editor')
        native=d/'editor/.lake/build/bin/patchelf'
        assert hashlib.sha256(native.read_bytes()).hexdigest()==RECEIPT['native']
        assert make(work,native,REPO)==RECEIPT['packages']
    run('lake','build','Audit',cwd=proof)
    run('lake','env','leanchecker','--fresh','Audit',cwd=proof)
    env=os.environ.copy()
    if not trial: env['BEFORE']='1'
    env['PACKAGES']=str(work)
    r=run('lake','env','lean','-DwarningAsError=true',HERE/'Check.lean',cwd=proof,env=env,text=True,capture_output=True)
    assert r.stdout.splitlines()==RECEIPT['trial' if trial else 'prior']
    if trial:
        modules(REPO,proof)
        for n in ['Include','LegacyNamed','Previous','Before','Admission','BeforeRemove','BeforeProvider','ProviderAdmission']:
            f=n+'.lean'
            if (HERE/f).exists():shutil.copyfile(HERE/f,proof/f)
            run('lake','env','lean','-DwarningAsError=true','-o','.lake/build/lib/lean/'+n+'.olean',f,cwd=proof)
        run('lake','env','leanchecker','--fresh','ProviderAdmission',cwd=proof)

if __name__=='__main__':
    assert RECEIPT['patch']==hashlib.sha256((HERE/'named.patch').read_bytes()).hexdigest()
    with TemporaryDirectory(prefix='patchelf-named-lookup-') as tmp:
        d=Path(tmp);cases=d/'packages';cases.mkdir()
        for trial in [False,True]:
            b=d/str(trial);audit(b,trial,cases);shutil.rmtree(b)
