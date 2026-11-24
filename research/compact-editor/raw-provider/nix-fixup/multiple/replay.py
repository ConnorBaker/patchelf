"""Rebuild the chosen package, verify its measurement, then optionally run the ordinary Nix hook."""
import argparse
import json
import os
from pathlib import Path
import runpy
import subprocess as sp
import sys
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

here=Path(__file__).resolve().parent
repo=here.parents[4]
arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('--choice',choices=('stock-5b','factored','advancing','retired','shared','selected'),default='selected')
arg.add_argument('--packages',action='store_true',help='also replay installed and changing-provider profiles (selected, shared, retired or advancing)')
arg.add_argument('--nixpkgs',type=Path,default=Path.home()/'Packages/nixpkgs')
args=arg.parse_args()
release_dir=here.parents[2]/'resolution-note/repeat'
receipt_path=release_dir/'direct-shared-package.json' if args.choice=='selected' else here/(args.choice+'.json')
receipt=json.loads(receipt_path.read_text())
def run(*cmd,**kw):
    sp.run(cmd,check=True,**kw)
def output(*cmd,**kw):
    return sp.check_output(cmd,text=True,**kw).strip()
assert output('lean','--version')==receipt['sdk']
with TemporaryDirectory(prefix='patchelf-nix-source-') as work, TemporaryFile() as archive:
    w=Path(work); editor=w/'editor'
    run('git','-C',repo,'archive',receipt['commit'],'editor',stdout=archive)
    archive.seek(0)
    with tarfile.open(fileobj=archive) as t: t.extractall(w,filter='data')
    if args.choice != 'selected':
        run('git','apply',here/(args.choice+'.patch'),cwd=w)
        index=dict(os.environ,GIT_INDEX_FILE=str(w/'index'),GIT_DIR=output('git','-C',repo,'rev-parse','--absolute-git-dir'),GIT_WORK_TREE=str(w))
        run('git','read-tree',receipt['commit'],cwd=w,env=index)
        run('git','add','--','editor',cwd=w,env=index)
        assert output('git','write-tree',cwd=w,env=index)==receipt['distribution']
    run('./proofs/check',cwd=editor)
    run('lake','build','patchelf','Editor:shared',cwd=editor)
    measure=runpy.run_path(str(release_dir/'direct_release.py'))['measurements']
    for key,value in measure(editor,receipt['distribution'],receipt_path).items():
        assert receipt[key]==value, (key,receipt[key],value)
    if args.choice in ('shared','selected'):
        run(sys.executable,'-B',here/'inclusion/replay.py',editor)
    if args.packages:
        assert args.choice in ('selected','shared','retired','advancing')
        nix='e902dab146e77632cd5cf450cb73de07d785511b'
        def pinned(name): return sp.check_output(['git','-C',args.nixpkgs,'show',nix+':'+name])
        (w/'hook.sh').write_bytes(pinned('pkgs/development/tools/misc/patchelf/setup-hook.sh'))
        setup=pinned('pkgs/stdenv/generic/setup.sh'); start=setup.index(b'isELF() {')
        (w/'predicate.sh').write_bytes(setup[start:setup.index(b'\n}',start)+2]+b'\n')
        (w/'reference').write_text('/nix/store/06vv1xkkvplq5jsbdl7kwacs2ll47myl-patchelf-0.15.2/bin/patchelf')
        for name in ['PATCHELF_DEBUG','dontPatchELF','LD_LIBRARY_PATH']: os.environ.pop(name,None)
        for script in [here.parent/'package.py',here.parent/'variants.py',here.parent/'inventory.py',here/'readonly.py']:
            run(sys.executable,'-B',script,w)
        sources=(w/'inventory/cases').read_text()
        for v in ['four-normal','four-swapped','six-normal','six-swapped']:
            sources+=str(w/'variants'/(v+'.input'))+'\t'+str(w/'variants'/v/'engine.so')+'\n'
        (w/'all-cases').write_text(sources)
        native=editor/'.lake/build/bin/patchelf'
        run(sys.executable,'-B',here/'vary.py',w,native)
        run(sys.executable,'-B',here/'set_cases.py',w/'fitting',native)
        env=dict(os.environ,LEAN_PATH=':'.join(map(str,[editor/'proofs/.lake/build/lib/lean',editor/'.lake/build/lib/lean',
            editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean'])),NIX_FIXUP_CASES=str(w/'all-cases'),
            VARYING_ROOT=str(w/'changing'),SET_CASES=str(w/'fitting/set-inputs'))
        for mod in ['Packages','Varying','SetCases']:
            run('lean','--load-dynlib='+str(editor/'.lake/build/lib/libelf__editor_Editor.so'),here/(mod+'.lean'),env=env)
