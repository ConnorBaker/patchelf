"""Rebuild the cross-family alternatives on d192 in a new, caller-owned directory."""
from pathlib import Path
import argparse, os, shutil, subprocess as sp, tarfile, json, hashlib, gzip
D=Path(__file__).resolve().parent;REPO=D.parents[4]
BASE='d19257ac571c896d2862883266ea23b64ceffc72'
BAT='4af7237d146261353907b06a01b6f3fc06cfa067'
def run(*args,**kw):return sp.run(list(map(str,args)),check=True,**kw)
def main(w,scanner):
    w.mkdir(exist_ok=False);os.chdir(w)
    p=sp.Popen(['git','-C',REPO,'archive',BASE,'editor','tests','src','research/production-cli-parity/interpreter-path/glibc-loader-alias/lookup.c'],stdout=sp.PIPE)
    with tarfile.open(fileobj=p.stdout,mode='r|') as t:t.extractall(w,filter='data')
    if p.wait():raise RuntimeError('archive failed')
    ext=w/'editor/proofs/.lake/packages/batteries';ext.parent.mkdir(parents=True)
    run('git','clone','--quiet','--shared',REPO/'editor/proofs/.lake/packages/batteries',ext)
    run('git','-C',ext,'checkout','--quiet','--detach',BAT)
    for n in ['cross-cases.py','variants.py','orders.py','storage-scan.py','bench.py','NameFold.lean','Sources.lean']:shutil.copy(D/n,w/n)
    for n in ['cross.py','retired.py','examples.py']:shutil.copy(D.parent/n,w/n)
    shutil.copy(D/'AllTypes.lean',w/'editor/proofs/AllTypes.lean')
    assert hashlib.sha256(scanner.read_bytes()).hexdigest()=='0f2d6bb31c9f5badffee5854ff60ab01dd60c22d222f62a105159c766a8f1ed1'
    shutil.copy(scanner,w/'pinned-scanner')
    env=dict(os.environ,LEAN_PATH=':'.join(str(x) for x in [w,w/'editor/proofs/.lake/build/lib/lean',w/'editor/.lake/build/lib/lean',ext/'.lake/build/lib/lean']))
    def build(label,proofs=True):
        run('lake','build',cwd=w/'editor');shutil.copy(w/'editor/.lake/build/bin/patchelf',w/label)
        if proofs:run('lake','-d','proofs','build',cwd=w/'editor')
    def apply(p):run('git','apply',D/p)
    def types():
        x=run('lake','-d','proofs','env','lean','proofs/AllTypes.lean',cwd=w/'editor',capture_output=True).stdout
        assert x==(D/'theorem-types.txt').read_bytes()
        run('lake','-d','proofs','env','leanchecker','--fresh','Audit',cwd=w/'editor')
    build('selected-cross');types()
    apply('candidate.patch');build('with-tails');types()
    dy=w/'editor/Editor/Dynamic.lean';shutil.copy(dy,w/'cross-with-tails.lean')
    for n in ['Resident.lean','FileRealization.lean']:shutil.copy(w/'editor/proofs'/n,w/(n+'.with'))
    shutil.copy(w/'selected-cross',w/'original');shutil.copy(w/'with-tails',w/'direct')
    run('python3',REPO/'research/compact-editor/raw-provider/nix-fixup/multiple/set_cases.py',w/'gnu',w/'original')
    run('python3','examples.py',w);run('python3','cross.py')
    import sys
    sys.path.insert(0,str(w));import retired
    retired.library(w/'alias-input.so','char a_symbol_name[4]; int observe(void){return a_symbol_name[0];}', '-Wl,--disable-new-dtags,-rpath=a_symbol_name')
    apply('fresh-only.patch');build('fresh-only')
    shutil.copy(w/'cross-with-tails.lean',dy)
    dy.write_text(dy.read_text().replace('(fitting ++ elsewhere).findSome?','(elsewhere.reverse ++ fitting.reverse).findSome?'))
    build('reverse-tails',False)
    for mode in ['reflexivity','only-fold','only-final','indexed']:
        run('python3','variants.py',REPO,mode);build(mode)
    for mode in ['selected-cross','fresh-only','with-tails','reverse-tails','reflexivity','only-fold','only-final','indexed']:run('python3','cross-cases.py',mode)
    for module in ['NameFold','Sources']:
        run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',module+'.olean',module+'.lean',env=env)
    (w/'MigrationJoin.lean').write_text('import NameFold\nimport Sources\n')
    run('lean','-o','MigrationJoin.olean','MigrationJoin.lean',env=env);run('leanchecker','--fresh','MigrationJoin',env=env)
    run('python3','orders.py');run('python3','storage-scan.py')
    gdir=sp.check_output(['git','-C',REPO,'rev-parse','--absolute-git-dir']).decode().strip()
    cmpenv=dict(os.environ,GIT_DIR=gdir,TMPDIR=str(w))
    run('python3','editor/tests/comparison.py',w/'with-tails','--nix-scanner',w/'pinned-scanner',env=cmpenv)
    run('python3','bench.py','selected-cross','only-fold','only-final','with-tails','indexed')
    for f in ['editor/Editor/Dynamic.lean','editor/proofs/Resident.lean','editor/proofs/FileRealization.lean']:
        (w/f).write_bytes(sp.check_output(['git','-C',REPO,'show',BASE+':'+f]))
    apply('lazy-fold.patch');build('lazy-fold')
    run('lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o','NameFold.olean','NameFold.lean',env=env)
    run('python3','cross-cases.py','lazy-fold');run('python3','bench.py','selected-cross','only-fold','lazy-fold')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory',type=Path);p.add_argument('scanner',type=Path)
    a=p.parse_args();main(a.directory.resolve(),a.scanner.resolve())
