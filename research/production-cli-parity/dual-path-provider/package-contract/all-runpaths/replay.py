"""Recompile the certified package operation and check the recorded package runs."""
import argparse, hashlib, json, os, shutil, subprocess as sp, sys, tempfile
from pathlib import Path
sys.dont_write_bytecode = True
from graph import graph

args = argparse.ArgumentParser()
for arg in ('repo','lower','sdk','editor'):
    args.add_argument('--'+arg,type=Path,required=True)
a = args.parse_args()
repo,lower,sdk,editor = (p.resolve() for p in (a.repo,a.lower,a.sdk,a.editor))
this = Path(__file__).resolve().parent
common = 'research/production-cli-parity/dual-path-provider'
pin = '2be342edbe823b40a4f82661d99a322d0b20e437'
expected = json.loads((this/'bindings.json').read_text())
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(editor)=='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
with tempfile.TemporaryDirectory(prefix='package-rpath-') as tmp:
    work = Path(tmp)
    env = os.environ | {'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(work)+':'+str(lower)}
    def run(cmd,**kw):return sp.run(cmd,cwd=work,env=env,check=True,**kw)
    for name,rec in expected.items():
        src = lower.joinpath(*name.split('.')).with_suffix('.lean')
        if name.startswith(('Cli.','Patchelf.')):
            assert digest(src)==rec['source'] and digest(src.with_suffix('.olean'))==rec['olean'],name
    for name in ['Selected','Runtime','Qualify','Election','Decode','SourceAction','Package','Count','Apply']:
        src = work/(name+'.lean')
        if name in ('Selected','Runtime','Qualify'):
            path = 'normalize/selector' if name=='Selected' else 'package-contract/retag'
            src.write_bytes(sp.check_output(['git','-C',repo,'show',f'{pin}:{common}/{path}/{src.name}']))
        else:shutil.copyfile(this/src.name,src)
        run([sdk/'lean','-DwarningAsError=true','-o',src.with_suffix('.olean'),src])
    for name in ('Election','Package','Count'):
        run([sdk/'leanchecker',name])
    assert graph(['Package','Count'],sdk,work,lower)==expected
    output=run([sys.executable,this/'guest.py','--editor',editor,'--helpers',repo/common,
                '--lean',sdk/'lean','--runner',work/'Apply.lean'],capture_output=True).stdout
    assert json.loads(output)==json.loads((this/'guest.json').read_text())
print('Source bindings, three kernels, independently reopened bytes and Bash provider controls passed.')
