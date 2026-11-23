"""Rebuild and check the actual 10298194e public command plus its proof-only suffix."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REV = '10298194e63749b5b5d197b87b43b1e38c26295b'
ROOT = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())

def source(path):
    return subprocess.check_output(['git','-C',ROOT,'show',f'{REV}:{path}'])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def run(sdk, product, binary, work):
    env = dict(os.environ, PATH=f"{sdk}:{os.environ['PATH']}")
    if product is None:
        project = work/'editor'
        paths = subprocess.check_output(['git','-C',ROOT,'ls-tree','-r','--name-only',REV,'editor'],text=True)
        for name in paths.splitlines():
            if name.startswith('editor/tests/') or name.endswith('.md'): continue
            dst = work/name
            dst.parent.mkdir(parents=True,exist_ok=True)
            dst.write_bytes(source(name))
        subprocess.run([sdk/'lake','build','patchelf'],cwd=project,env=env,check=True)
        product = project/'.lake/build/lib/lean'
        binary = project/'.lake/build/bin/patchelf'
    snap = json.loads((HERE/'bindings.json').read_text())
    for name, pair in snap['imports'].items():
        assert digest(source('editor/'+name+'.lean'))==pair['source'],name
        assert digest((product/(name+'.olean')).read_bytes())==pair['olean'],name
    proof = work/'proof'
    proof.mkdir()
    env['LEAN_PATH']=f'{proof}:{product}'
    shutil.copyfile(HERE/'Digits4096.lean',proof/'Digits4096.lean')
    (proof/'Main.lean').write_bytes(b'import Digits4096\n'+source('editor/Main.lean')+(HERE/'Command.suffix').read_bytes())
    for name in ('Digits4096','Main'):
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],cwd=proof,env=env,check=True)
        assert digest((proof/(name+'.olean')).read_bytes())==snap['proof'][name],name
    subprocess.run([sdk/'leanchecker','--fresh','Main'],cwd=proof,env=env,check=True)
    audit=subprocess.check_output([sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean'],cwd=proof,env=env)
    assert audit==(HERE/'axioms.log').read_bytes()
    original=work/'no-rpath-armhf'
    original.write_bytes(source('tests/no-rpath-prebuild/no-rpath-armhf'))
    assert digest(original.read_bytes())==snap['control']['input']
    dest=work/'out'
    for extra,stdout in [([],b''),(['--print-interpreter'],b'/lib/ld-linux-armhf.so.3\n')]:
        dest.write_bytes(b'untouched')
        result=subprocess.run([binary,'--page-size','4096','--set-interpreter','/'+'x'*4096,'--set-rpath','/example',
                               '--output',dest,'--print-rpath','--print-needed',*extra,original],capture_output=True)
        assert (result.stdout,result.stderr,result.returncode)==(stdout,b'patchelf: unsupported interpreter resize\n',1)
        assert dest.read_bytes()==b'untouched'
    print(audit.decode().strip())
    print('Two actual file controls passed; original and destination remained intact.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
    p.add_argument('--product',type=Path,help='already compiled 10298194e editor library')
    p.add_argument('--binary',type=Path,help='matching unextended public executable')
    a=p.parse_args()
    if bool(a.product)!=bool(a.binary):p.error('--product and --binary must be paired')
    with TemporaryDirectory(prefix='compact-command-law-') as d:
        run(a.sdk.resolve(),a.product and a.product.resolve(),a.binary and a.binary.resolve(),Path(d))
