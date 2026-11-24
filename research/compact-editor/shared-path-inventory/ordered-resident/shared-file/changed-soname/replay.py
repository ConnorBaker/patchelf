"""Cold replay using a pinned Git archive, the same SDK and the local Batteries object store."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess as sp,sys,tempfile
here = Path(__file__).resolve().parent
parent = 'ab3ab3199570756a0223769d25ebb133b0980b8c'
batteries = '4af7237d146261353907b06a01b6f3fc06cfa067'
native = '7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b'
def run(*args,**kw):
    return sp.run([str(a) for a in args],check=True,**kw)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main(w, repo, want_shared, separate):
    archive = w/'source.tar'
    with archive.open('wb') as f:run('git','-C',repo,'archive',parent,'editor',stdout=f)
    run('tar','-xf',archive,'-C',w);archive.unlink()
    editor=w/'editor';proofs=editor/'proofs'
    donor=repo/'editor/proofs/.lake/packages/batteries'
    local=proofs/'.lake/packages/batteries';local.parent.mkdir(parents=True)
    run('git','-c','advice.detachedHead=false','clone','-q','--shared',donor,local)
    run('git','-C',local,'checkout','-q','--detach',batteries)
    run('lake','build',cwd=editor)
    exe=editor/'.lake/build/bin/patchelf'
    assert sha(exe)==native
    shutil.copyfile(exe,w/'prior');(w/'prior').chmod(0o755)
    run('git','apply',here/'changed-soname.patch',cwd=w)
    if want_shared:run('git','apply',here/'shared-reader.patch',cwd=w)
    if separate:run('git','apply',here/'separate-ticket.patch',cwd=w)
    run('lake','build',cwd=editor)
    assert sha(exe)==('11cc863045ed0c2b8dce59e25c737894b39aca9997c409eaf9844e237c170153' if want_shared else native)
    run('lake','build','Audit',cwd=proofs)
    run('lake','env','leanchecker','--fresh','Audit',cwd=proofs)
    for name in ['OneInput','Named','WheelStage','SourceFile','SonameFile']:
        run('lake','env','lean','-R','.','-DwarningAsError=true','-DmaxHeartbeats=200000',name+'.lean',cwd=proofs)
    for name in ['Admission','Qualify','Argv','Contract']:
        shutil.copyfile(here/(name+'.lean'),proofs/(name+'.lean'))
    run('lake','env','lean','-R','.','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',
        '.lake/build/lib/lean/Admission.olean','Admission.lean',cwd=proofs)
    run('lake','env','leanchecker','--fresh','Admission',cwd=proofs)
    (w/'fixtures').mkdir()
    shutil.copyfile(here.parents[1]/'packages.py',w/'fixtures/packages.py')
    shutil.copyfile(here/'controls.py',w/'controls.py')
    run(sys.executable,'-B','controls.py',cwd=w)
    assert json.loads((w/'fixtures/observed.json').read_text())==json.loads((here/'controls.json').read_text())
    verdicts=run('lake','env','lean','-R','.','-DwarningAsError=true','-DmaxHeartbeats=200000','Qualify.lean',
        cwd=proofs,env=os.environ|{'CONTROLS':str(w/'fixtures')},capture_output=True,text=True)
    assert verdicts.stdout==(here/'qualified.txt').read_text()
    run(sys.executable,'-B',here/'argv.py',cwd=w)
    assert json.loads((w/'argv.json').read_text())==json.loads((here/'argv.json').read_text())
    run('lake','env','lean','-R','.','-DwarningAsError=true','-DmaxHeartbeats=200000',
        'Argv.lean',cwd=proofs,env=os.environ|{'CONTROLS':str(w/'fixtures')})
    if not want_shared:
        digests=run('lake','env','lean','-R','.','Contract.lean',cwd=proofs,capture_output=True,text=True)
        assert digests.stdout==(here/'declaration-digests.txt').read_text()
        run('git','apply',here/'bare.patch',cwd=w)
        run('lake','env','lean','-R','.','-DwarningAsError=true','-DmaxHeartbeats=200000','SonameFile.lean',cwd=proofs)
if __name__=='__main__':
    repo=Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
    with tempfile.TemporaryDirectory(prefix='patchelf-ordered-soname-replay-') as scratch:
        main(Path(scratch),repo,'--shared-reader' in sys.argv[1:],'--separate-producers' in sys.argv[1:])
