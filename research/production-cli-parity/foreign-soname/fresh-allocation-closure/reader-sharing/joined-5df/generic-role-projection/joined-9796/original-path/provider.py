"""Exercise the inserted RUNPATH using a distinguishable, callable native provider."""
import argparse, hashlib, json, os, re, shutil, subprocess
from pathlib import Path

ap=argparse.ArgumentParser(description=__doc__)
for opt in ('case','provider','out'):
    ap.add_argument('--'+opt,type=lambda s:Path(s).resolve(),required=True)
a=ap.parse_args()
a.out.mkdir()
spelling='libc.so.6'
folder=a.out/spelling
folder.mkdir()
candidate=folder/'libapt-private.so.0.0'
pristine=a.provider.read_bytes()
digest=lambda data:hashlib.sha256(data).hexdigest()
assert digest(pristine)=='2b7844823f2efd1e4bac6fe66d009bd6ecd1b0046b3278ad4ce41938dc28cea2'
old=b'2.8.4\0';new=b'9.7.6\0'
assert pristine.count(old)==1 and pristine.index(old)==328520
worlds={'original':pristine,'marked':pristine.replace(old,new)}
observed={}
env=os.environ.copy()
for key in ('LD_PRELOAD','LD_LIBRARY_PATH','LD_AUDIT'):env.pop(key,None)
env['LD_DEBUG']='libs'
for world,provider in worlds.items():
    candidate.write_bytes(provider)
    rows={}
    for stage in ('source','middle','removed','again'):
        f=a.case/stage
        cmd=subprocess.run([f,'--version'],cwd=a.out,env=env,text=True,capture_output=True)
        assert cmd.returncode==0
        chosen,=re.findall(r'calling init: (.*libapt-private.so.0.0)\s*$',cmd.stderr,re.M)
        target=(world=='marked' and stage=='middle')
        version='apt '+('9.7.6' if target else '2.8.4')+' (arm64)'
        assert cmd.stdout.strip()==version
        assert (chosen==spelling+'/libapt-private.so.0.0')==(stage=='middle')
        assert chosen.startswith('/') or stage=='middle'
        rows[stage]=dict(file=digest(f.read_bytes()),selected=chosen,stdout=version,status=0)
    observed[world]=dict(provider=digest(provider),rows=rows)
(a.out/'choices.json').write_text(json.dumps(observed,indent=2)+'\n')
