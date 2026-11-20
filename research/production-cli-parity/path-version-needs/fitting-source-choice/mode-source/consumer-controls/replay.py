"""Run from a new directory using the pinned product, original and provider trees."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
for name in ('product', 'source', 'providers', 'alternate', 'lean', 'imports', 'out'):
    parser.add_argument('--' + name, type=Path, required=True)
args = parser.parse_args()
for name, value in vars(args).items():
    setattr(args, name, value.resolve())
def digest(data):
    return hashlib.sha256(data).hexdigest()
assert digest(args.source.read_bytes()) == '55444970cf04f83865aeec71fbc237ca0879b2bed9b7bbc9108ad47d6de429f3'
assert digest(args.product.read_bytes()) == '2b0b153c0c42256c5b428fd8cd42d9d0eaa9fd9483fc305bf3a7e9275b2afb9b'
args.out.mkdir()
os.chdir(args.out)
Path('providers').symlink_to(args.providers)
Path('source.so').write_bytes(args.source.read_bytes())
def run(cmd,**kwargs):
    return subprocess.run(cmd,check=True,text=True,capture_output=True,**kwargs).stdout
def change(source,target,changes):
    data=bytearray(Path(source).read_bytes())
    for pos,new in changes:
        data[pos:pos+len(new)]=new
    Path(target).write_bytes(data)
def reorder(source,target,off,width):
    bs=Path(source).read_bytes()
    change(source,target,[(off,bs[off+width:off+2*width]+bs[off:off+width])])
def edit(source,target):
    run([args.product,'--force-rpath','--set-rpath','$ORIGIN/providers','--output',target,source])
edit('source.so','correct.so')
change('correct.so','wrong-versym.so',[(0x302,b'\x02\x00')])
for label,offset in [('linked',0x20000),('runtime',0x30000)]:
    change('correct.so',f'{label}-kept-runpath.so',[(offset+16,struct.pack('<Q',29))])
    change('correct.so',f'{label}-zero-count.so',[(offset+0xd8,bytes(8))])
reorder('correct.so','order-policy.so',0x30020,16)
reorder('correct.so','ordered-jmprel.so',0x338,24)
reorder('source.so','split-order-source.so',0x30020,16)
edit('split-order-source.so','split-order-output.so')
env=dict(os.environ,LEAN_PATH=str(args.imports))
run([args.lean,'-DwarningAsError=true',str(here/'ReadRoles.lean')],env=env)
outputs=['correct','wrong-versym','linked-kept-runpath','runtime-kept-runpath','linked-zero-count','runtime-zero-count','order-policy','ordered-jmprel']
def read(source,targets):
    return run([args.lean,'--run',str(here/'ReadRoles.lean'),source,*[s+'.so' for s in targets]],env=env)
readings=read('source.so',outputs)+read('split-order-source.so',['split-order-output'])
guests={}
for name in ['source','correct','wrong-versym','split-order-source','split-order-output']:
    g=run([sys.executable,'-c','import ctypes,sys;d=ctypes.CDLL(sys.argv[1]);print(d.answer(),d.second_need())','./'+name+'.so'],env=dict(os.environ,LD_LIBRARY_PATH=str(args.alternate)))
    guests[name]=g.strip()
report=dict(readings=readings,guests=guests,files={q.name:digest(q.read_bytes()) for q in sorted(Path().glob('*.so'))})
Path('report.json').write_text(json.dumps(report,indent=2)+'\n')
if (here/'expected.json').exists():
    assert report == json.loads((here/'expected.json').read_text())
print('Two original files edited, nine actual observer checks, five native calls.')
