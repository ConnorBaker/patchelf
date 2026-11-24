"""Build the pinned candidate in a temporary archive and kernel-check public IO equality."""
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
REV = '6e2c9c9f83f2262b1441191a0618f1922251935f'
PATCHES = ('steps', 'continuations', 'grouped', 'selected-filename')

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check(root, batteries):
    archive = subprocess.check_output(['git','-C',ROOT,'archive',REV,'editor'])
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        files.extractall(root, filter='data')
    editor = root/'editor'
    current = editor/'Main.lean'
    historical = root/'historical.lean'
    historical.write_bytes(current.read_bytes())
    for name in PATCHES:
        patch = HERE.parent/'implementations'/(name+'.patch')
        subprocess.run(['git','apply','--include=editor/Main.lean',patch],cwd=root,check=True)
    subprocess.run(['lake','build'], cwd=editor, check=True, stdout=sys.stderr)
    stage = root/'comparison'
    stage.mkdir()
    subject = stage/'Main.lean'
    subject.write_bytes(subprocess.check_output([sys.executable,HERE/'materialize.py',historical,current]))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[stage,editor/'.lake/build/lib/lean',batteries])))
    checked = subprocess.run(['lean','-DwarningAsError=true','-o','Main.olean','Main.lean'],
                             cwd=stage,env=env,check=True,capture_output=True,text=True)
    expected = ['projectParser','argvMeaning','argvFromEveryLegacyCommand',
                'rawArgvAgreement','textArgvAgreement','printBeforeTransport']
    rows = checked.stdout.splitlines()
    assert not checked.stderr and len(rows)==len(expected)
    for name,row in zip(expected,rows):
        assert (name+"' depends on axioms: [propext, Classical.choice, Quot.sound]") in row
    subprocess.run(['leanchecker','--fresh','Main'],cwd=stage,env=env,check=True)
    return dict(original=sha(historical),candidate=sha(current),native=sha(editor/'.lake/build/bin/patchelf'),
                source=sha(subject),module=sha(stage/'Main.olean'),axiom_reports=rows,fresh_exit=0)

if __name__=='__main__':
    default = ROOT/'editor/proofs/.lake/packages/batteries/.lake/build/lib/lean'
    batteries = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else default
    with tempfile.TemporaryDirectory(prefix='patchelf-argv-equality.') as tmp:
        print(json.dumps(check(Path(tmp), batteries),indent=2))
