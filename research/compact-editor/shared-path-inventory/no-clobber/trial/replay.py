"""Rebuild only the bounded candidate; optionally audit the released ten proof roots."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[4]
BASE = '1c88b14c7cec93b97b34cf4491a84e659164c026'
REPEAT = REPO/'research/compact-editor/resolution-note/repeat'
SHA = '8e085b905cf6f41de3579597d81ae9a589ba4a7243b96d767ea932c6b53969d1'


def verify(p, expected):
    assert hashlib.sha256(p.read_bytes()).hexdigest() == expected, p


def kernel(d, lib):
    release = runpy.run_path(str(REPEAT/'replay.py'))['read_release']('no-sort')
    tool = 'Batteries/Tactic/OpenPrivate'
    (d/tool).parent.mkdir(parents=True)
    (d/(tool+'.lean')).write_bytes(subprocess.check_output(['git','-C',Path.home()/'Packages/mathlib4/.lake/packages/batteries',
        'show', json.loads((REPEAT/'bindings.json').read_text())['batteries']+':'+tool+'.lean']))
    modules = ['OneInput','Snapshot','Published','FlagFile','ClearedWord']
    for m in modules:
        src = {'FlagFile': REPEAT.parents[1]/'package-options/FlagFile.lean',
               'ClearedWord': REPEAT.parents[1]/'clear-version/ClearedWord.lean'}.get(m, REPEAT/(m+'.lean'))
        shutil.copyfile(src, d/(m+'.lean'))
    for name in ['multi-input','clear-nodeflib','one-input']:
        subprocess.run(['patch','-s','--fuzz=0','Published.lean',REPEAT/(name+'.patch')],cwd=d,check=True)
    subprocess.run(['patch','-s','-p1','--fuzz=0','-i',REPEAT.parents[1]/'raw-provider/component-split/file-proofs.patch'],cwd=d,check=True)
    for m in modules:
        f = d/(m+'.lean')
        f.write_text(f.read_text().replace('if_true','ite_true').replace('if_false','ite_false'))
    for recipe in release['materializers']:
        runpy.run_path(str(REPEAT/recipe))['materialize'](d)
    for m, src in release['additional_proofs'].items():
        if src:
            shutil.copyfile(REPEAT/src, d/(m+'.lean'))
        modules.append(m)
    for m in modules:
        verify(d/(m+'.lean'),release['proof_sources'][m])
    f=d/'OneInput.lean'
    old='[] [] {} false false false none none []'
    assert f.read_text().count(old)==1
    f.write_text(f.read_text().replace(old,old+' false'))
    report = (HERE/'proof.log').read_text()
    audit = ['import Published','import FlagFile','import ClearedWord','import Editor.SearchPath.FirstProvider']
    audit += ['import '+m for m in release['audit_imports']]
    (d/'Audit.lean').write_text('\n'.join(audit)+'\n'+''.join('#print axioms '+line.split("'")[1]+'\n' for line in report.splitlines()))
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(d),str(lib)]))
    for m in [tool,*modules,'Audit']:
        r=subprocess.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',m+'.olean',m+'.lean'],
                         cwd=d,env=env,check=True,capture_output=True,text=True)
        if m=='Audit':
            assert r.stdout==report
    subprocess.run(['leanchecker','--fresh','Audit'],cwd=d,env=env,check=True)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('upstream',type=Path)
    p.add_argument('--kernel',action='store_true')
    a=p.parse_args()
    assert '4.36.0-rc2' in subprocess.check_output(['lean','--version'],text=True)
    verify(a.upstream,'48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261')
    with tempfile.TemporaryDirectory(prefix='no-clobber-comparison-') as tmp:
        d=Path(tmp)
        subprocess.run(['tar','xf','-'],input=subprocess.check_output(['git','archive',BASE,'editor'],cwd=REPO),cwd=d,check=True)
        editor=d/'editor'; exe=editor/'.lake/build/bin/patchelf'; lib=editor/'.lake/build/lib/lean'
        subprocess.run(['lake','build','patchelf','Editor.DynamicPrefixProof','Editor.SearchPath.FirstProvider'],cwd=editor,check=True)
        verify(exe,'8570432d6522d33a00a0bb79f23709cf4409b8e7ddae82cfa903f7061524a061')
        chosen=d/'selected';shutil.copy2(exe,chosen)
        subprocess.run(['patch','-s','--fuzz=0','-p1','-i',HERE/'command.patch'],cwd=editor,check=True)
        subprocess.run(['lake','build','patchelf'],cwd=editor,check=True)
        verify(exe,SHA)
        r=subprocess.check_output([sys.executable,'-B',HERE/'commands.py',a.upstream.resolve(),chosen,exe],text=True)
        assert r==(HERE/'results.log').read_text()
        print(r,end='')
        if a.kernel:
            proof=d/'proof'; proof.mkdir()
            kernel(proof,lib)

if __name__=='__main__':
    main()
