"""Build the two source-pinned readers, kernel-check the public graph and replay package cases."""
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
from cases import DISJOINT, SHARED, sha

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
REV = '392703b1941fe471ac03553830d08214620cf00a'


def check(work, patch, digest):
    root=work/patch.stem
    root.mkdir()
    source=subprocess.check_output(['git','-C',REPO,'archive',REV,'editor'])
    with tarfile.open(fileobj=io.BytesIO(source)) as tar:
        tar.extractall(root,filter='data')
    e=root/'editor'
    p=e/'proofs'
    dep=p/'.lake/packages/batteries'
    dep.parent.mkdir(parents=True)
    pin=json.loads((p/'lake-manifest.json').read_text())['packages'][0]['rev']
    subprocess.run(['git','clone','-q','--shared',REPO/'editor/proofs/.lake/packages/batteries',dep],check=True)
    subprocess.run(['git','-C',dep,'checkout','-q','--detach',pin],check=True)
    for argv,cwd in [(['git','apply',patch],root),(['lake','build','patchelf'],e),
                     (['lake','env','lean','-DwarningAsError=true','Editor/Versions.lean'],e),
                     (['lake','build','Audit'],p),(['lake','env','leanchecker','--fresh','Audit'],p)]:
        subprocess.run(argv,cwd=cwd,check=True)
    tool=e/'.lake/build/bin/patchelf'
    assert sha(tool.read_bytes())==digest
    keep=work/(patch.stem+'-native')
    shutil.copyfile(tool,keep)
    keep.chmod(0o755)
    shutil.rmtree(root)
    return keep


def compare(script,args,receipt):
    got=subprocess.check_output([sys.executable,'-B',HERE/script,*args])
    assert json.loads(got)==json.loads((HERE/receipt).read_text()),script


if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-version-readers-') as tmp:
        work=Path(tmp)
        first=check(work,HERE/'disjoint.patch',DISJOINT)
        second=check(work,HERE/'shared-aux.patch',SHARED)
        compare('cases.py',[first],'chains.json')
        compare('cases.py',['--shared',second],'chains.json')
        compare('parents.py',[second,first],'parents.json')
