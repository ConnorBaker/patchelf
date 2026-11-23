"""Replay the installed optional print law on the selected source and the rejected one-window comparator."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
parent=runpy.run_path(str(HERE.parent/'replay.py'))
source=parent['source']
REV='c8b905da8ac1dac9d56e61072c52fb2562213d92'

def verify(sdk,root):
    original=source('editor/Main.lean')
    maintained=subprocess.check_output(['git','-C',HERE,'show',f'{REV}:editor/Main.lean'])
    assert maintained.startswith(original)
    suffix=maintained[len(original):]
    assert len(suffix.splitlines())==11
    env=dict(os.environ,PATH=f"{sdk}:{os.environ['PATH']}")
    paths=[n+'.lean' for n in json.loads((HERE.parent/'bindings.json').read_text())['imports']]
    for mode in ('trial','ordinary'):
        project=root/mode/'editor'
        for n in [*paths,'Editor/output.c','lakefile.lean','lake-manifest.json','lean-toolchain']:
            file=project/n; file.parent.mkdir(exist_ok=True,parents=True)
            file.write_bytes(source('editor/'+n))
        if mode=='trial':
            patch=HERE.parents[1]/'one-window/lean/candidate.patch'
            subprocess.run(['patch','--fuzz=0','-s','-p1','-i',patch],cwd=project.parent,check=True)
        with (project/'Main.lean').open('ab') as stream:stream.write(suffix)
        command=[sdk/'lake','build','+Main:olean' if mode=='trial' else 'patchelf']
        build=subprocess.run(command,cwd=project,env=env,capture_output=True,text=True)
        if mode=='trial':
            log=build.stdout+build.stderr
            assert build.returncode!=0 and 'Main.lean:185:4: Type mismatch' in log and 'this (Header.check src)' in log,log
            assert not (project/'.lake/build/lib/lean/Main.olean').exists()
            continue
        assert build.returncode==0,build.stdout+build.stderr
        product=project/'.lake/build/lib/lean'
        binary=project/'.lake/build/bin/patchelf'
        snap=json.loads((HERE.parent/'bindings.json').read_text())
        assert sha256(binary.read_bytes()).hexdigest()==snap['control']['binary_tested']
        for n,row in snap['imports'].items():
            if n!='Main':assert sha256((product/(n+'.olean')).read_bytes()).hexdigest()==row['olean']
        env['LEAN_PATH']=str(product)
        frozen=json.loads((HERE/'result.json').read_text())
        assert sha256((project/'Main.lean').read_bytes()).hexdigest()==frozen['source']
        subprocess.run([sdk/'lean','-DwarningAsError=true','--setup','.lake/build/ir/Main.setup.json',
                        '-o',root/'strict.olean','Main.lean'],cwd=project,env=env,check=True)
        assert (root/'strict.olean').read_bytes()==(product/'Main.olean').read_bytes()
        assert sha256((root/'strict.olean').read_bytes()).hexdigest()==frozen['proof_olean']
        subprocess.run([sdk/'leanchecker','--fresh','Main'],cwd=project,env=env,check=True)
        audit=project/'Audit.lean'
        audit.write_text('import Main\n#print axioms CommandLaw.printBefore\n')
        evidence=subprocess.check_output([sdk/'lean','-DwarningAsError=true',audit],cwd=project,env=env,text=True)
        assert evidence.strip()==json.loads((HERE/'result.json').read_text())['axioms']
        report=runpy.run_path(str(HERE/'controls.py'))['run'](binary,root)
        assert report==json.loads((HERE/'result.json').read_text())['controls']
        print('Rejected the changed selector; checked the ordinary theorem and six public file outcomes.')
        print(evidence.strip())

if __name__=='__main__':
    with TemporaryDirectory(prefix='compact-print-proof-') as tmp:
        verify(Path(sys.argv[1]).resolve(),Path(tmp))
