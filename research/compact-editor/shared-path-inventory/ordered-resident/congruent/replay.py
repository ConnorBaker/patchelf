"""Cold research replay on the recorded GNU AArch64 toolchain."""
import io
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tarfile
from tempfile import TemporaryDirectory

import check

packet=Path(__file__).resolve().parent
repo=Path(sp.check_output(['git','-C',packet,'rev-parse','--show-toplevel'],text=True).strip())
source='5738d9a6cb3bf873fc59cf5767314215174d5d77'
master='2b4b49d36b62690860414dd127f567be4f1f3208'
def run(*args,cwd=None,env=None):
    return sp.run(args,cwd=cwd,env=env,check=True,text=True)

def replay(w):
    archive=sp.check_output(['git','-C',repo,'archive',source,'editor'])
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(w,filter='data')
    editor=w/'editor'
    proofs=editor/'proofs'
    binary=editor/'.lake/build/bin/patchelf'
    def patch(p,reverse=False):
        run('git','apply','--no-index',*(['-R'] if reverse else []),p,cwd=w)
    patch(packet.parent/'combined.patch')
    previous=w/'resident.lean'
    shutil.copyfile(editor/'Editor/Dynamic.lean',previous)
    for label,delta in [('resident',None),('growth','growth.patch'),('compact','compact.patch')]:
        if delta:
            patch(packet/delta)
        run('lake','build','patchelf',cwd=editor)
        shutil.copy2(binary,w/label)
        if label=='growth':
            patch(packet/'growth-proof.patch')
            run('./proofs/check',cwd=editor)
            patch(packet/'growth-proof.patch',True)
            patch(packet/delta,True)
    run('./proofs/check',cwd=editor)
    run(sys.executable,'-B',packet/'include.py',previous,editor/'Editor/Dynamic.lean',
        packet/'inclusion.tail',w/'Includes.lean')
    env=dict(os.environ,LEAN_PATH=str(w)+os.pathsep+str(editor/'.lake/build/lib/lean'))
    for mod in ('Bound','Offer','Includes'):
        if mod!='Includes':
            shutil.copyfile(packet/(mod+'.lean'),w/(mod+'.lean'))
        run('lean','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean',cwd=w,env=env)
        run('leanchecker','--fresh',mod,cwd=w,env=env)
    up=w/'upstream';up.mkdir()
    for f in ['patchelf.cc','patchelf.h','elf.h']:
        (up/f).write_bytes(sp.check_output(['git','-C',repo,'show',master+':src/'+f]))
    run('c++','-std=c++17','-O0','-D_FILE_OFFSET_BITS=64','patchelf.cc','-o','reference',cwd=up)
    exes={'upstream':up/'reference',**{k:w/k for k in ('resident','growth','compact')}}
    packages=w/'cases';packages.mkdir()
    observed=check.compare(exes,packages)
    expected=json.loads((packet/'result.json').read_text())
    # The reference here builds from the three pinned sources. Compare all program results
    # separately from its compiler-dependent binary digest.
    observed['native'].pop('upstream');expected['native'].pop('upstream')
    assert observed==expected
    orig=packages/'fixed/original.so';mid=orig.with_name('mid.so');out=orig.with_name('final.so')
    def compare(mode,dest):
        return sp.check_output(['lake','env','lean','--run',packet/'Detached.lean',
                                mode,orig,dest],cwd=proofs,text=True).strip()
    assert 'entries 6 -> 0; Except.error' in compare('move',mid)
    assert check.process(mid,'client.so')==[17,377,387,377,403]
    run(w/'compact','--replace-needed','libold.so','libanswer.so','--output',out,mid)
    seen=check.readers(out)
    assert seen['indices']==[377,435,377,403,397] and seen['pool'][1]==445
    assert check.process(out,'client.so')==[53,377,387,377,403]
    assert 'entries 6 -> 0; Except.error' in compare('compare',out)
    run(w/'compact','--replace-needed','libold.so','libanswer.so','--output',out,orig)
    assert 'entries 6 -> 6; Except.ok' in compare('compare',out)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-congruent-replay.') as tmp:
        replay(Path(tmp))
