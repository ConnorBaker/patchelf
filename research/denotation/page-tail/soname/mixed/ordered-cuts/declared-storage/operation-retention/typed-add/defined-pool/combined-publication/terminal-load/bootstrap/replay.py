"""Replay the opt-in library API and kernel on a matching product tier (no AOT)."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import shutil
import struct
import subprocess
import tarfile
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument('sdk', type=Path, help='Lean 4.29.1 bin directory')
p.add_argument('product', type=Path, help='flat, bound 15113183 project/Cli VM module root')
p.add_argument('research', type=Path)
p.add_argument('--fresh',type=Path,help='rebuild receipt from build.py with verified source and import bindings')
args = p.parse_args()
sdk, product, research = (x.resolve() for x in (args.sdk, args.product, args.research))
ledger = json.load(gzip.open(here/'bindings.json.gz'))
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
fresh = json.loads(args.fresh.read_text()) if args.fresh else None
if fresh:
    assert fresh['source'] == ledger['source'] and set(fresh['facets']) == set(ledger['modules'])
for name, row in ledger['modules'].items():
    for ext, expected in row['facets'].items():
        assert sha(product/(name.replace('.', '/') + ext)) == (fresh['facets'][name][ext] if fresh else expected), name
with tempfile.TemporaryDirectory(prefix='elf-bootstrap-replay-') as folder:
    w = Path(folder)
    env = dict(os.environ, PATH=str(sdk) + ':' + os.environ['PATH'], LEAN_PATH=f'{w}:{product}')
    def run(argv):
        return subprocess.run(argv, cwd=w, env=env, check=True, capture_output=True, text=True).stdout
    for name in ['BootstrapPath', 'ReachedWP', 'FinalClosure', 'Site', 'Print']:
        if name == 'BootstrapPath':
            src = next(research.rglob('pathless-contract/BootstrapPath.lean'))
        elif name == 'ReachedWP':
            src = research/'lean-api-audits/removal-effect-wp/wp/ReachedWP.lean'
        else:
            src = here/(name+'.lean')
        shutil.copyfile(src, w/(name+'.lean'))
        print(run(['lean', '-DwarningAsError=true', '-o', name+'.olean', name+'.lean']), end='')
    run(['leanchecker', 'Print'])
    with tarfile.open(here/'inputs.tar.xz') as ar:
        ar.extractall(w, filter='data')
    shutil.copyfile(here/'GenericMain.lean', w/'GenericMain.lean')
    (w/'generic.rev').write_text(ledger['source'])
    (w/ledger['source']).mkdir()
    (w/ledger['source']/'lib').symlink_to(product, target_is_directory=True)
    (w/'profiles').mkdir()
    run(['objcopy','--strip-all','orig','profiles/stripped'])
    (w/'frameCases').mkdir()
    b=bytearray((w/'orig').read_bytes())
    stop=next(q for q in range(0x2fe18,0x2fe18+416,16) if struct.unpack_from('<Q', b,q)[0]==0)
    struct.pack_into('<QQ',b,stop+16,15,0)
    (w/'frameCases/inactive').write_bytes(b)
    (w/'MainOnly.lean').write_text('import Patchelf.Main\n')
    run(['lean','--run','MainOnly.lean','--force-rpath','--set-rpath','$ORIGIN/../lib','--output','candidate','orig'])
    assert sha(w/'candidate')=='085bd2eea88f625560414e0d992d224367db000e96d0bb5b438d0a123588ed28'
    print(run(['python3',here/'cases.py',w,sdk]),end='')
    expected=json.load(gzip.open(here/'result.json.gz'))['commands']
    actual=json.loads((w/'generic-cases.json').read_bytes())
    def comparable(v):
        if isinstance(v,dict):return {k: comparable(val) for k,val in v.items() if k not in ['mtime','mode']}
        if isinstance(v,list):return [comparable(val) for val in v]
        return v
    assert comparable(expected)==comparable(actual)
    assert int(actual['osabi']['out']['mode'],8)&0o111
    assert actual['identity']['out']['mode']=='0o640'
    variants=[('changed-register','orig',0x1c2d8,0x82),('no-exec','orig',68,4)]
    for name,old,pos,v in variants:
        b=bytearray((w/old).read_bytes());b[pos]=v;(w/name).write_bytes(b)
    b=bytearray((w/'candidate').read_bytes())
    add=struct.unpack_from('<I',b,0x1c2d8)[0]
    # Redirect the pair's ADD immediate to the first inactive row on this page.
    target=0x3fe18+21*16
    assert target//4096==0x3fe18//4096
    struct.pack_into('<I',b,0x1c2d8,(add&~(0xfff<<10))|((target%4096)<<10))
    (w/'candidate-decoy').write_bytes(b)
    checks=run(['lean','--run',here/'GenericRead.lean','orig','orig','candidate','candidate-decoy','changed-register',
        'frameCases/inactive','general/osabi.out','no-exec'])
    assert checks == json.load(gzip.open(here/'result.json.gz'))['reader']
    print(checks,end='')
