"""Rebuild both native certificate probes, compare exported expression bodies and replay real packages."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p/'editor/proofs').is_dir())
releases = repo/'research/compact-editor/resolution-note/repeat'

def run(args, **kw):
    return subprocess.run(args, check=True, **kw)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def expressions(stage, editor, label):
    target = stage/('graph-'+label)
    target.mkdir()
    modules = ['Main']+[p.stem for p in (editor/'proofs').glob('*.lean')]
    modules += ['.'.join(p.relative_to(editor).with_suffix('').parts) for p in (editor/'Editor').rglob('*.lean')]
    roots = (editor/'proofs/Audit.lean').read_text().split('      throwError')[0]
    names = [n for n in re.findall(r'``([a-zA-Z_][\w.]*)',roots)
             if n not in ('propext','Classical.choice','Quot.sound')]
    assert len(names)==len(set(names))==26
    (target/'roots').write_text('\n'.join(names))
    run(['lake','env','lean','-DwarningAsError=true',here/'Graph.lean'],cwd=editor/'proofs',
        env=dict(os.environ,POOL_GRAPH=str(target),POOL_MODULES=','.join(modules)))
    assert all((target/n).is_file() for n in names)
    assert all((target/n).is_file() for n in ['main','mainBytes','Resident.certifiedWrites','Resident.prediction'])
    return {f.name:digest(f) for f in target.iterdir()}

def build(stage, editor, receipt, label):
    editor.parent.mkdir(exist_ok=True)
    archive = run(['git','-C',repo,'archive',receipt['distribution'],'editor'],capture_output=True)
    run(['tar','-x'],input=archive.stdout,cwd=editor.parent)
    run(['./proofs/check'],cwd=editor)
    run(['lake','build','patchelf'],cwd=editor)
    assert digest(editor/'.lake/build/bin/patchelf')==receipt['editor_sha256']
    exports = expressions(stage,editor,label)
    proofs = editor/'proofs'
    if label=='direct':
        for file in [here.parent/'Agreement.lean',here/'Consumers.lean']:
            target=stage/file.name
            shutil.copy2(file,target)
        env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[stage,editor/'.lake/build/lib/lean',
            proofs/'.lake/build/lib/lean',proofs/'.lake/packages/batteries/.lake/build/lib/lean'])))
        for n in ['Agreement','Consumers']:
            run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=stage,env=env)
        run(['leanchecker','--fresh','Consumers'],cwd=stage,env=env)
    shutil.copy2(here/'PoolProbe.lean',proofs)
    with (proofs/'lakefile.toml').open('a') as f:
        f.write('\n[[lean_exe]]\nname = "pool_probe"\nroot = "PoolProbe"\n')
    run(['lake','build','pool_probe'],cwd=proofs)
    prefix = Path(run(['lean','--print-prefix'],text=True,capture_output=True).stdout.strip())
    run(['cc','-c','-I'+str(prefix/'include'),here/'probeInit.c','-o',stage/'probeInit.o'])
    bin = proofs/'.lake/build/bin'
    run(['leanc','-o',bin/'probe',stage/'probeInit.o','@'+str(bin/'pool_probe.rsp'),
         '-Wl,--wrap=lean_io_mark_end_initialization'])
    return exports

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-pool-public-') as tmp:
        work=Path(tmp)
        def rec(name): return json.loads((releases/('direct-'+name+'.json')).read_text())
        old=build(work,work/'old/editor',rec('resident-writes'),'old')
        direct=build(work,work/'editor',rec('string-lookup'),'direct')
        assert old==direct
        run(['python3','-B',here/'compare.py',work,repo])
