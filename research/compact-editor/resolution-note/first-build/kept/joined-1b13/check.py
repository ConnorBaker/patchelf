"""Replay the inherited first-cache resource and its public file theorem on the joined candidate."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here=Path(__file__).resolve().parent
kept=here.parent
affine=kept.parent/'affine-resource'
compact=kept.parents[2]
editor=Path(sys.argv[1]).resolve()
r=json.loads((here/'results.json').read_bytes())
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
binary=editor/'.lake/build/bin/patchelf'
assert digest(binary)==r['native'] and digest(editor/'Editor/Dynamic.lean')==r['dynamic']
with tempfile.TemporaryDirectory(prefix='patchelf-join-first-note-') as tmp:
    work=Path(tmp)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join(map(str,(work,editor/'.lake/build/lib/lean',editor/'proofs/.lake/build/lib/lean',
        editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean')))
    def run(*args):
        return subprocess.run(args,cwd=work,env=env,check=True,capture_output=True)
    for name in 'OriginalPlace Backing Source Win Projection Windows ReadNote Metadata PackageFirst FileFirst Keep Flagged'.split():
        path=name+'.lean'
        options=(kept/path,affine/path,compact/'strict-shorter'/path,compact/'armhf-interpreter-prefix/projected'/path)
        shutil.copyfile(next(p for p in options if p.exists()),work/path)
        if name=='OriginalPlace':
            run('patch','--batch','-p0','-i',affine/'packed.patch')
            run('patch','--batch','-p1','-i',here/'placement.patch')
        assert digest(work/path)==r['sources'][name],name
        run('lean','-DwarningAsError=true','-o',name+'.olean',path)
        assert digest(work/(name+'.olean'))==r['interfaces'][name],name
    run('leanchecker','--fresh','Flagged')
    for name,src,expected in [('zlib','/nix/store/nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2/lib/libz.so.1','yes'),
                              ('hello','/nix/store/hwrycgha80xa6n743pfqa3s1wn4bakx7-hello-2.12.3/bin/hello','no')]:
        out=work/name
        run(binary,'--no-clobber-old-sections','--build-resolution-cache','--output',out,src)
        checked=run('lean','--load-dynlib='+str(editor/'.lake/build/lib/libelf__editor_Editor.so'),'--run',affine/'Apply.lean',src,out,expected)
        assert checked.stdout.decode().strip()==r['forecast'][name]
        print(name,checked.stdout.decode().strip())
