"""Rebuild and check both file-publication designs on ae6211e82. Supply a new directory."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess as sp,sys,tarfile
D=Path(__file__).resolve().parent
REPO=D.parents[4]
BASE='ae6211e8284d19e81bcae6da2c3ed45bfc964352'
BAT='4af7237d146261353907b06a01b6f3fc06cfa067'
def run(*a,**kw):return sp.run(list(map(str,a)),check=True,**kw)
def archive(path):
    p=sp.Popen(['git','-C',REPO,'archive',BASE,'editor'],stdout=sp.PIPE)
    with tarfile.open(fileobj=p.stdout,mode='r|') as t:t.extractall(path,filter='data')
    if p.wait():raise RuntimeError('archive failed')
def lake(w,*a,**kw):return run('lake',*a,cwd=w/'editor',**kw)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def main(w):
    w.mkdir(exist_ok=False);os.chdir(w);archive(w)
    ext=w/'editor/proofs/.lake/packages/batteries';ext.parent.mkdir(parents=True)
    run('git','clone','--quiet','--shared',REPO/'editor/proofs/.lake/packages/batteries',ext)
    run('git','-C',ext,'checkout','--quiet','--detach',BAT)
    receipt=json.loads((D/'receipt.json').read_text())
    lake(w,'build');lake(w,'-d','proofs','build')
    exe=w/'editor/.lake/build/bin/patchelf'
    assert digest(exe)==receipt['normal_native']
    original=(w/'editor/proofs/SourceFile.lean').read_text()
    run('git','apply',D/'publication.patch')
    lake(w,'-d','proofs','build');lake(w,'-d','proofs','env','leanchecker','--fresh','Audit')
    run(sys.executable,D/'inplace.py',D.parent/'packages.py',exe,w/'controls')
    assert json.loads((w/'inplace.json').read_text())==json.loads((D/'inplace.json').read_text())
    verdict=lake(w,'-d','proofs','env','lean',D/'Check.lean',env=dict(os.environ,CONTROLS=str(w/'controls')),capture_output=True)
    assert verdict.stdout.decode().splitlines()==receipt['source_qualification']
    shutil.copy(D/'Admission.lean',w/'Admission.lean')
    strict=w/'strict';strict.mkdir()
    lake(w,'-d','proofs','env','lean','-R','proofs','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',strict/'SourceFile.olean','proofs/SourceFile.lean')
    imports=[w,strict,w/'editor/proofs/.lake/build/lib/lean',w/'editor/.lake/build/lib/lean',ext/'.lake/build/lib/lean']
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,imports)))
    run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o','Admission.olean','Admission.lean',env=env)
    run('leanchecker','--fresh','Admission',env=env)
    run(sys.executable,D/'cost.py',REPO)
    assert json.loads((w/'costs.json').read_text())==json.loads((D/'costs.json').read_text())
    pair=w/'append';pair.mkdir();archive(pair)
    dst=pair/'editor/proofs/.lake/packages/batteries';dst.parent.mkdir(parents=True);dst.symlink_to(ext)
    prior=(D.parent/'Source.lean').read_text()
    (pair/'editor/proofs/SourceFile.lean').write_text(original+'\nnamespace OrderedNames\nopen Header\n'+prior[prior.index('/-- The ordered assignments'):])
    audit=(w/'editor/proofs/Audit.lean').read_text().replace(receipt['shared_digest'],receipt['straight_append_digest'])
    (pair/'editor/proofs/Audit.lean').write_text(audit)
    lake(pair,'build');lake(pair,'-d','proofs','build');lake(pair,'-d','proofs','env','leanchecker','--fresh','Audit')
    assert digest(pair/'editor/.lake/build/bin/patchelf')==digest(exe)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
