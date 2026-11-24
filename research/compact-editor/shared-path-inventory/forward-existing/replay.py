"""Rebuild in a caller-supplied empty directory with Lean 4.36.0-rc2 on PATH."""
from pathlib import Path
import argparse, os, shutil, subprocess as sp, tarfile

D=Path(__file__).resolve().parent
REPO=D.parents[3]
BASE='1621f48b80cfb7032170476f48c108aba22ed255'
BAT='4af7237d146261353907b06a01b6f3fc06cfa067'
def run(*args,**kw):return sp.run(list(map(str,args)),check=True,**kw)
def archive(root):
    p=sp.Popen(['git','-C',REPO,'archive',BASE,'editor'],stdout=sp.PIPE)
    with tarfile.open(fileobj=p.stdout,mode='r|') as t:t.extractall(root,filter='data')
    if p.wait():raise RuntimeError('archive failed')
def main(w):
    w.mkdir(exist_ok=False);os.chdir(w)
    archive(w); a=w/'ablation';a.mkdir();archive(a)
    ext=w/'editor/proofs/.lake/packages/batteries';ext.parent.mkdir(parents=True)
    run('git','clone','--quiet','--shared',REPO/'editor/proofs/.lake/packages/batteries',ext)
    run('git','-C',ext,'checkout','--quiet','--detach',BAT)
    other=a/'editor/proofs/.lake/packages/batteries';other.parent.mkdir(parents=True);other.symlink_to(ext)
    for f in ('ablate.py','cross.py','examples.py','qualify.py','retired.py','costs.py','OrdinarySource.lean','FileSource.lean','CheckCases.lean','Joint.lean'):shutil.copy(D/f,w/f)
    lake=lambda root,*args:run('lake',*args,cwd=root/'editor')
    lake(w,'build');lake(w,'-d','proofs','build')
    shutil.copy(w/'editor/.lake/build/bin/patchelf',w/'original')
    run('git','apply',D/'existing.patch')
    lake(w,'build');lake(w,'build','Editor.TerminalRow')
    lake(w,'-d','proofs','build','AbiFile','Warning','ClearFile','NoSort','ClearedWord','FlagFile','Published','SourceFile','PathConstruction')
    shutil.copy(w/'editor/.lake/build/bin/patchelf',w/'direct')
    run('python3',REPO/'research/compact-editor/raw-provider/nix-fixup/multiple/set_cases.py',w/'gnu',w/'original')
    run('python3','examples.py',w);run('python3','qualify.py');run('python3','retired.py');run('python3','cross.py')
    env=dict(os.environ,LEAN_PATH=':'.join(str(x) for x in [w,w/'editor/proofs/.lake/build/lib/lean',w/'editor/.lake/build/lib/lean',ext/'.lake/build/lib/lean']))
    for f in ['OrdinarySource','FileSource','Joint']:
        run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',f+'.olean',f+'.lean',env=env)
    run('lean','CheckCases.lean',env=env);run('leanchecker','--fresh','Joint',env=env)
    run('python3','ablate.py')
    lake(a,'build');lake(a,'build','Editor.TerminalRow')
    lake(a,'-d','proofs','build','SourceFile','Published','FlagFile','ClearedWord','NoSort','ClearFile','Warning','AbiFile')
    lake(a,'-d','proofs','env','lean','-o','proofs/.lake/build/lib/lean/Remain.olean','proofs/Remain.lean')
    lake(a,'-d','proofs','env','leanchecker','--fresh','Remain')
    run('python3','costs.py',REPO)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory',type=Path);main(p.parse_args().directory.resolve())
