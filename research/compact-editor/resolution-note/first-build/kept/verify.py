"""Rebuild every optional module against one already-built guarded editor."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = here.parents[4]
editor = Path(sys.argv[1]).resolve()
receipt = json.loads((here/'proofs.json').read_text())
base = receipt['source']
def git(*args):
    return subprocess.check_output(['git','-C',repo,*args])
def digest(file):
    return sha256(file.read_bytes()).hexdigest()
assert subprocess.check_output(['lean','--version'],text=True).strip()==receipt['sdk']
for row in git('ls-tree','-r','--name-only',base,'editor').decode().splitlines():
    name = Path(row).relative_to('editor')
    if name.suffix not in {'.lean','.c','.toml','.json'} or name.parts[0]=='tests':
        continue
    f = editor/name
    if name == Path('Main.lean'):
        assert digest(f)==receipt['main_sha256']
    else:
        assert f.read_bytes()==git('show',base+':'+row),row
assert digest(editor/'.lake/build/bin/patchelf')==receipt['native_sha256']
with tempfile.TemporaryDirectory(prefix='patchelf-kept-notes-') as tmp:
    work = Path(tmp)
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(map(str,[work,editor/'.lake/build/lib/lean',
        editor/'proofs/.lake/build/lib/lean',editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']))
    def run(*args):
        subprocess.run(args,check=True,cwd=work,env=env)
    for name in ['Gate','Keep','KeptWindows','OriginalPlace','Backing','Source','Win','Projection',
                 'Windows','ReadNote','Metadata','PackageFirst','FileFirst','Flagged']:
        source = here/(name+'.lean')
        if not source.exists():
            source = {'Win':here.parents[2]/'strict-shorter/Win.lean',
                      'Projection':here.parents[2]/'armhf-interpreter-prefix/projected/Projection.lean'}.get(
                           name, here.parent/'affine-resource'/(name+'.lean'))
        shutil.copyfile(source,work/source.name)
        if name=='OriginalPlace':
            run('patch','--batch','-p0','-i',here.parent/'affine-resource/packed.patch')
        run('lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
        assert digest(work/(name+'.olean'))==receipt['oleans'][name],name
    for name in ('Gate','KeptWindows','Flagged'):
        run('leanchecker','--fresh',name)
