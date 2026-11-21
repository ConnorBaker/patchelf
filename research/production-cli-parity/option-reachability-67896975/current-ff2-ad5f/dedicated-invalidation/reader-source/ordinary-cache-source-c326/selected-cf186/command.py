"""Compare the selected normal command to the source-qualified predicted file on eight originals."""
import argparse, hashlib, json, os, pathlib, subprocess, tempfile
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
for name in ['lib','sdk','native','originals','out']:
    parser.add_argument('--'+name,type=Path,required=True)
parser.add_argument('names',nargs='+')
a=parser.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
native=a.native.resolve()
native_hash='08fab0861f3363a70dd0646ae4ba89a1cf9a169a5fd120b91aa2bffe189ccbcd'
fd=None
if native.suffix=='.zst':
    fd=os.memfd_create('selected-patchelf')
    subprocess.run(['zstd','-dc',native],stdout=fd,check=True)
    os.fchmod(fd,0o700)
    native=Path(f'/proc/self/fd/{fd}')
assert sha(native.read_bytes())==native_hash
env=dict(os.environ,LEAN_PATH=str(a.lib.resolve()),PATH=str(a.sdk.resolve())+os.pathsep+os.environ['PATH'])
result={}
accepted={'cpp-cache','alias-1.so','edges-after/ignored-info.so','edges-after/erased-empty-9.so'}
refused={'alias-0.so','version-alias.so','edges-after/erased-section-symbol.so','edges-after/erased-info.so'}
assert set(a.names)==accepted|refused and len(a.names)==8
os.umask(0o022)
with tempfile.TemporaryDirectory() as temp:
    t=Path(temp);pred=t/'prediction';original=t/'INPUT';out=t/'OUT'
    for name in a.names:
        b=(a.originals/name).read_bytes();original.write_bytes(b)
        pred.unlink(missing_ok=True)
        r=subprocess.run([a.sdk.resolve()/'lean','--run',Path(__file__).with_name('Predict.lean').resolve(),original,pred],cwd=t,env=env,capture_output=True,text=True,check=True)
        assert pred.exists()==(name in accepted),name
        info={'input':sha(b),'qualification':r.stdout.strip(),'expected':sha(pred.read_bytes()) if pred.exists() else None,'runs':[]}
        for preexisting in [False,True]:
            out.unlink(missing_ok=True)
            if preexisting:out.write_bytes(b'sentinel');out.chmod(0o640)
            rc=subprocess.run([native,'--remove-needed','libfoo.so','--output','OUT','INPUT'],cwd=t,env=env,capture_output=True,pass_fds=(fd,) if fd is not None else ())
            actual=out.read_bytes() if out.exists() else None
            if pred.exists():assert rc.returncode==0 and actual==pred.read_bytes(),name
            if rc.returncode:assert actual==(b'sentinel' if preexisting else None),name
            assert original.read_bytes()==b
            mode=out.stat().st_mode & 0o7777 if actual is not None else None
            if preexisting:assert mode==0o640
            if not preexisting and pred.exists():assert mode==0o755
            info['runs'].append(dict(existing=preexisting,code=rc.returncode,stdout=rc.stdout.decode(),stderr=rc.stderr.decode(),mode=oct(mode)if mode is not None else None,sha256=sha(actual) if actual is not None else None))
        result[name]=info
a.out.write_text(json.dumps(result,indent=2)+'\n')
