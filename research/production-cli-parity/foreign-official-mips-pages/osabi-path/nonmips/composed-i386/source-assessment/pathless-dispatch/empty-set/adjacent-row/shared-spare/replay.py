"""In a fresh parent replay, rebind only the three changed or dependent modules."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess
def verify(d, here, env, baseline):
    t=d/'shared';t.mkdir();(t/'run').mkdir()
    shutil.copytree(d/'model',t/'model')
    for name in ('Adjacent.lean','build.sh'):
        shutil.copy(d/name,t/name)
    subprocess.run(['patch','-p0','-i',here/'Adjacent.patch'],cwd=t,check=True)
    for f in (d/'run').rglob('*'):
        if not f.is_file():continue
        n=f.relative_to(d/'run')
        if n.as_posix().startswith(('Adjacent.','Patchelf/CLI/Flags.','Patchelf/Main.')):continue
        p=t/'run'/n;p.parent.mkdir(parents=True,exist_ok=True);p.symlink_to(f)
    subprocess.run(['sh','build.sh'],cwd=t,check=True,env=env)
    changes=json.loads((here/'delta.json').read_text())
    merged=dict(baseline,**changes)
    e=dict(env,LEAN_PATH=str(t/'run')+os.pathsep+env['LOWER'])
    for n,row in merged.items():
        p=t/'run'/(n+'.olean')
        assert hashlib.sha256(p.read_bytes()).hexdigest()==row['olean'],n
        for k,sha in row['direct'].items():assert sha==merged[k]['olean'],(n,k)
        if n not in changes:continue
        src=(t/'Adjacent.lean') if n=='Adjacent' else t/'model/lean'/(n+'.lean')
        assert hashlib.sha256(src.read_bytes()).hexdigest()==row['source'],n
        deps=subprocess.check_output([Path(env['SDK'])/'bin/lean','--deps',src],cwd=t,env=e,text=True).splitlines()
        assert {str(Path(p).relative_to(t/'run').with_suffix('')) for p in deps if Path(p).is_relative_to(t/'run')}==set(row['direct']),n
    obs=subprocess.check_output(['python3',here/'check.py'],cwd=d,env=dict(env,PYTHONPATH=str(d)),text=True)
    assert json.loads(obs)==json.loads((here/'results.json').read_text())
    print('Shared checkSpare verified at Main, including old and second NULL values.')
