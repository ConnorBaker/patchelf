"""Cold replay, using a pinned GNU AArch64 system and the selected Lean SDK on PATH."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import io
import json
import os
import shutil
import subprocess as sp
import sys
import tarfile

packet = Path(__file__).resolve().parent
repo = Path(sp.check_output(['git','-C',packet,'rev-parse','--show-toplevel'],text=True).strip())
commit = '5738d9a6cb3bf873fc59cf5767314215174d5d77'

def run(args, cwd, env=None):
    return sp.run(args,cwd=cwd,env=env,check=True)

def shellout(args, cwd, env=None):
    return sp.check_output(args,cwd=cwd,env=env,text=True).strip()

def verify(work):
    with tarfile.open(fileobj=io.BytesIO(sp.check_output(['git','-C',repo,'archive',commit,'editor']))) as archive:
        archive.extractall(work,filter='data')
    editor = work/'editor'
    proofs = editor/'proofs'
    binary = editor/'.lake/build/bin/patchelf'
    run(['lake','build','patchelf'],editor)
    base = work/'prior'
    shutil.copy2(binary,base)
    assert sha256(base.read_bytes()).hexdigest()=='56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407'
    run(['git','apply','--no-index',packet/'combined.patch'],work)
    run(['lake','build','patchelf'],editor)
    assert sha256(binary.read_bytes()).hexdigest()=='7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b'
    run(['./proofs/check'],editor)
    ext=work/'extension';ext.mkdir()
    shutil.copy2(packet/'Source.lean',ext)
    run(['lake','env','lean','-DwarningAsError=true','-R',ext,'-o',ext/'Source.olean',ext/'Source.lean'],proofs)
    checked = dict(os.environ,LEAN_PATH=str(ext)+os.pathsep+shellout(['lake','env','printenv','LEAN_PATH'],proofs))
    run(['leanchecker','--fresh','Source'],proofs,checked)
    actual=json.loads(shellout([sys.executable,'-B',packet/'packages.py',base,binary,work/'cases'],work))
    with gzip.open(packet/'cases.json.gz','rt') as stream:
        assert actual==json.load(stream)
    for name in ('mirror','dynamic','version','all','fixed'):
        folder=work/'cases'/name
        probe = shellout(['lean',packet/'Case.lean'],proofs,dict(checked,INDEX_SOURCE=str(folder/'original.so'),INDEX_OUTPUT=str(folder/'replace.so')))
        assert probe.splitlines()[0]=='prior prediction: '+('true' if name=='mirror' else 'false')
        assert ('unavailable' in probe)==(name=='fixed')
        print(name,probe)
    # The migration proof shares the actual private definitions. Its archive contains
    # the original writer/realize function and the folded writer's existing equality.
    directory=work/'bridge'
    product=editor/'.lake/build/lib/lean'
    shutil.copytree(product/'Editor',directory/'Editor',ignore=lambda path,names:
        [n for n in names if n.startswith('Dynamic.')])
    source=directory/'Editor/Dynamic.lean'
    run([sys.executable,'-B',packet/'bridge.py',repo,editor,source,packet/'bridge.tail'],work)
    migration=shellout(['lake','env','lean','-R',directory,'-o',source.with_suffix('.olean'),source],editor)
    assert "depends on axioms: [propext, Classical.choice, Quot.sound]" in migration
    run(['leanchecker','--fresh','Editor.Dynamic'],editor,dict(os.environ,LEAN_PATH=str(directory)))

with TemporaryDirectory(prefix='ordered-resident-replay.') as tmp:
    verify(Path(tmp))
