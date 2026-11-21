"""Run with absolute local paths to the six pinned inputs described in README."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__)
for k in ('repo','lower','sdk','prior','reference','qemu','libc','loader'):
    ap.add_argument('--'+k,required=True,type=Path)
args=ap.parse_args()
a={k:v.resolve() for k,v in vars(args).items()}
src=Path(__file__).resolve().parent
def hashfile(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(pin,file):return subprocess.check_output(['git','-C',a['repo'],'show',pin+':'+file])
pins={'prior':'0d86cfbaaaf65a5c5a159df3e4a45d5fbd324fa39da3290b3736befceab02646','reference':'48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261','libc':'31f35ed4544db60e6d236b5a12ae4db9548c2d64be1bbd159ce7bba42b1f01aa','loader':'2475ee4a5f8337f1d64054826f7867725709aaf500a74c171ee5e084b8ce31bc'}
for key,want in pins.items():assert hashfile(a[key])==want,key
with tempfile.TemporaryDirectory(prefix='i386-adjacent-') as tmp:
    d=Path(tmp); run=d/'run'; run.mkdir()
    low=a['lower']; rev='fe6e3bea75ad49e52763fd238a8bb9b1dca33687'
    for n in ('Patchelf','Cli'):
        for f in (low/n).rglob('*'):
            if not f.is_file():continue
            rel=f.relative_to(low)
            if rel.as_posix().startswith(('Patchelf/CLI/Flags.','Patchelf/Main.')):continue
            t=run/rel; t.parent.mkdir(parents=True,exist_ok=True);t.symlink_to(f)
    for n in ('Adjacent.lean','Trial.lean','Compare.lean','prepare.py','exercise.py','watched.py','nullvalue.py','StageCase.lean','build.sh','run-controls.sh'):
        shutil.copy(src/n,d/n)
    model=d/'model'
    for n in ('Patchelf/CLI/Flags','Patchelf/Main'):
        dest=model/'lean'/(n+'.lean');dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(git(rev,'lean/'+n+'.lean'))
    (d/'MainTrial.lean').write_text('import Patchelf.Main\n')
    (model/'version').write_bytes(git(rev,'version'))
    subprocess.run(['patch','-p1','-i',src/'Flags.patch'],cwd=model,check=True)
    (d/'upstream-input').write_bytes(git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
    subprocess.run(['python3',src.parent/'single-null.py','upstream-input','original'],cwd=d,check=True)
    (d/'original').chmod(0o755);(d/'guest/lib').mkdir(parents=True);(d/'libs').mkdir()
    for n,k in [('libc.so.6','libc'),('ld-linux.so.2','loader')]:shutil.copy2(a[k],d/'guest/lib'/n)
    (d/'libs/libc.so.6').symlink_to('../guest/lib/libc.so.6')
    env=dict(os.environ,**{k.upper():str(v) for k,v in a.items()})
    for s in ('build.sh','run-controls.sh'):
        subprocess.run(['sh',s],cwd=d,env=env,check=True)
    assert json.loads((d/'results.json').read_text())==json.loads((src/'results.json').read_text())
    ledger=json.loads(gzip.decompress((src/'bindings.json.gz').read_bytes()))
    env.update(LEAN_PATH=f'{run}:{low}')
    env['PATH']=str(a['sdk']/'bin')+os.pathsep+env['PATH']
    watches=subprocess.check_output(['python3','watched.py'],cwd=d,env=env,text=True)
    assert json.loads(watches)==json.loads((src/'watched.json').read_text())
    values=subprocess.check_output(['python3','nullvalue.py'],cwd=d,env=env,text=True)
    assert json.loads(values)==json.loads((src/'nullvalue.json').read_text())
    stage=subprocess.check_output(['lean','-DwarningAsError=true','--run','StageCase.lean','original','after','nonzero','owner','watch','unbacked'],cwd=d,env=env,text=True)
    assert stage==(src/'stage.log').read_text()
    for name,r in ledger.items():
        obj=run/(name+'.olean')
        srcfile=(model/'lean'/(name+'.lean')) if name in ('Patchelf/Main','Patchelf/CLI/Flags') else (d/'Adjacent.lean' if name=='Adjacent' else low/(name+'.lean'))
        assert hashfile(srcfile)==r['source'] and hashfile(obj)==r['olean'],name
        deps=subprocess.check_output([a['sdk']/'bin/lean','--deps',srcfile],env=env,cwd=d,text=True).splitlines()
        actual={str(Path(p).relative_to(run).with_suffix('')):hashfile(Path(p)) for p in deps if Path(p).is_relative_to(run)}
        assert actual==r['direct'],name
    import runpy
    child=src/'shared-spare'
    runpy.run_path(str(child/'replay.py'))['verify'](d,child,env,ledger)
    print('Verified complete Main import graph and all seven × two × three actual operations.')
