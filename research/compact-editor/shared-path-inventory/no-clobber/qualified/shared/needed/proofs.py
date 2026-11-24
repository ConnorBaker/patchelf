"""Rebind the parent package's exact proof clients to the candidate's compiled imports."""
import hashlib
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE=Path(__file__).resolve().parent
REPO=HERE.parents[6]
sys.path.insert(0,str(REPO/'research/compact-editor/resolution-note/repeat'))
import replay

def source(lib, work, release):
    editor=lib.parents[3]
    assert release['commit']=='49fcd39bf49388925483e7f140830ed79557d69a'
    assert release['sdk'] in subprocess.check_output(['lean','--version'],text=True)
    replay.checked(HERE/'candidate.patch','6c3ad61341b8e205430a6d11b6049f3b6a45fef66b60d9db2940ca6b15e5e783')
    replay.checked(editor/'.lake/build/bin/patchelf','952928bc93c1706ea6f9e6f585f28f06b162fb1022c7087cb351e8989ed4c101')
    with tempfile.TemporaryDirectory() as tmp,tempfile.TemporaryFile() as archive:
        subprocess.run(['git','archive',release['commit'],'editor'],cwd=REPO,stdout=archive,check=True)
        archive.seek(0)
        with tarfile.open(fileobj=archive) as tar:tar.extractall(tmp,filter='data')
        subprocess.run(['git','apply',HERE/'candidate.patch'],cwd=tmp,check=True)
        assert all((editor/p).read_bytes()==(Path(tmp)/'editor'/p).read_bytes() for p in release['sources'])
    for p in release['interfaces']:
        release['interfaces'][p]=hashlib.sha256((lib/p).read_bytes()).hexdigest()
    release['proof_interfaces'].clear()
    return lib

replay.current_library=source
sys.argv+=['--release','retained-soname-file-proofs','--kernel']
def indices(work,env,lib):
    for path in (HERE/'OriginalIndices.lean',HERE.parent/'soname/StoredName.lean'):
        (work/path.name).write_bytes(path.read_bytes())
        subprocess.run(['lean','-o',path.stem+'.olean',path.name],cwd=work,env=env,check=True)
        subprocess.run(['leanchecker','--fresh',path.stem],cwd=work,env=env,check=True)
replay.main(after=indices)
