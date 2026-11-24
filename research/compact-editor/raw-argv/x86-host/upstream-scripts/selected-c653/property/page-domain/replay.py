"""Verify source inclusion for the combined editor using the authentic earlier allocator."""
from pathlib import Path
import os, shutil, subprocess as sp, sys
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
repo=next(p for p in here.parents if (p/'editor/lean-toolchain').is_file())
release=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else repo/'editor'
old='c653274db5ad91c123de0bff535945066ad2c82b'
selected='6658adc34985872dab13803bcabe5ce8b6845590'
def source(commit, path):
    return sp.check_output(['git','-C',repo,'show',commit+':'+str(path)],text=True)
with TemporaryDirectory(prefix='patchelf-readable-page-') as tmp:
    d=Path(tmp)
    for name in ('Editor/Header.lean','Editor/Section.lean','Editor/Dynamic.lean'):
        assert (release/name).read_text()==source(selected,'editor/'+name)
    for f in here.glob('*.lean'):shutil.copyfile(f,d/f.name)
    (d/'original.lean').write_text(source(old,'editor/Editor/Dynamic.lean'))
    mapped=source(old,'research/compact-editor/armhf-interpreter-prefix/joint-placement/mapped-allocation/Mapped.lean')
    # The core Rco intersection projections reduce to max/min by reflexivity.
    token='        simp [readable,show 0 < seg.file.len by omega,memory,finish,addr,guard,lo]'
    assert mapped.count(token)==1
    (d/'Mapped.lean').write_text(mapped.replace(token,token+'\n        rfl'))
    sp.run([sys.executable,here/'binder.py',d,d/'original.lean',release/'Editor/Dynamic.lean'],check=True)
    env=dict(os.environ,LEAN_PATH=':'.join(map(str,[d,release/'.lake/build/lib/lean',
           release/'proofs/.lake/packages/batteries/.lake/build/lib/lean'])))
    for mod in ('Mapped','Worlds','Parsed','Guard','Binder','Allocator'):
        sp.run(['lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean'],cwd=d,env=env,check=True)
    sp.run(['leanchecker','--fresh','Allocator'],cwd=d,env=env,check=True)
