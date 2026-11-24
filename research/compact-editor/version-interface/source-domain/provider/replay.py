"""Reconstruct either checked provider proof over pinned source and exercise a relocated wheel."""
import argparse
import hashlib
import os
import shutil
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p/'editor/proofs/RemoveSource.lean').is_file())
FIRST = REPO/'research/compact-editor/shared-path-inventory/ordered-resident/shared-file/changed-soname'
BASE = 'ab3ab3199570756a0223769d25ebb133b0980b8c'
NATIVE = '7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b'

def run(*args,**kw):
    return subprocess.run(args, check=True, **kw)

def materialize(work, refetch):
    editor=work/'editor'
    with (work/'source.tar').open('wb') as f:
        run('git','-C',REPO,'archive',BASE,'editor',stdout=f)
    run('tar','xf','source.tar',cwd=work)
    (work/'source.tar').unlink()
    original=(editor/'proofs/RemoveSource.lean').read_text()
    for patch in [FIRST/'changed-soname.patch',HERE/'provider.patch']+([HERE/'refetch.patch'] if refetch else []):
        run('git','apply',patch,cwd=work)
    proof=editor/'proofs'
    clone=proof/'.lake/packages/batteries'
    clone.parent.mkdir(parents=True)
    run('git','clone','-q','--shared',REPO/'editor/proofs/.lake/packages/batteries',clone)
    run('git','-C',clone,'checkout','-q','--detach','4af7237d146261353907b06a01b6f3fc06cfa067')
    run('lake','build','Audit',cwd=proof)
    run('lake','env','leanchecker','--fresh','Audit',cwd=proof)
    # Recheck the original REMOVE constructor verbatim against its projection.
    prologue=original[:original.index('structure Plan')].replace('import FittingNames','import RemoveSource\nimport FittingNames')
    constructor=original[original.index('def construct'):original.index('end PathRemoval')]
    (proof/'Migrate.lean').write_text(prologue.replace('private abbrev tags','private abbrev originalTags')+
        constructor.replace('def construct (','def previous (').replace('tags ns','originalTags ns')+
        (HERE/'migration.tail').read_text())
    run('lake','env','lean','-DwarningAsError=true','-o','.lake/build/lib/lean/Migrate.olean','Migrate.lean',cwd=proof)
    run('lake','env','leanchecker','--fresh','Migrate',cwd=proof)
    if not refetch:
        # Elaborate the alternative source under a separate namespace in the same kernel.
        run('git','apply',HERE/'refetch.patch',cwd=work)
        names=(proof/'SonameFile.lean').read_text().replace('OrderedNames','RefetchNames')
        alternate=(proof/'Provider.lean').read_text().replace('OrderedNames','RefetchNames').replace(
            'import SonameFile','import RefetchSoname').replace('WheelProvider','RefetchProvider')
        run('git','apply','--reverse',HERE/'refetch.patch',cwd=work)
        (proof/'RefetchSoname.lean').write_text(names)
        (proof/'RefetchProvider.lean').write_text(alternate)
        shutil.copyfile(HERE/'Choice.lean',proof/'Choice.lean')
        for module in ['RefetchSoname','RefetchProvider','Choice']:
            run('lake','env','lean','-DwarningAsError=true','-o',
                '.lake/build/lib/lean/'+module+'.olean',module+'.lean',cwd=proof)
        run('lake','env','leanchecker','--fresh','Choice',cwd=proof)
    return editor

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refetch',action='store_true')
    parser.add_argument('--native',type=Path,help='use a prebuilt native authenticated by SHA-256')
    opts=parser.parse_args()
    os.environ.pop('LEAN_PATH',None)
    os.environ.pop('PATCHELF_DEBUG',None)
    with TemporaryDirectory(prefix='patchelf-provider-cold-') as stage:
        editor=materialize(Path(stage),opts.refetch)
        if opts.native:
            native=opts.native.resolve()
        else:
            run('lake','build',cwd=editor)
            native=editor/'.lake/build/bin/patchelf'
        assert hashlib.sha256(native.read_bytes()).hexdigest()==NATIVE
        run(sys.executable,'-B',HERE/'packages.py',native,editor/'proofs')
