"""Rebuild the two research leaves on the matching selected 74a staged modules."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser()
p.add_argument('sdk_bin', type=Path)
p.add_argument('original', type=Path)
p.add_argument('prefix', nargs='+', type=Path, help='directories supplying the verified TargetSupport closure')
args = p.parse_args()
sdk = args.sdk_bin.resolve()
prefix = [d.resolve() for d in args.prefix]
graph = json.load(gzip.open(here.parent/'bindings-74.json.gz'))
seen = set()
def verify(n):
    if n in seen:
        return
    seen.add(n)
    rec = graph[n]
    for ext, digest in {'.lean':rec['sourceSHA'], **rec['facets']}.items():
        f = next(d/(n.replace('.','/')+ext) for d in prefix if (d/(n.replace('.','/')+ext)).is_file())
        assert hashlib.sha256(f.read_bytes()).hexdigest() == digest, f
    for d in rec['direct']:
        verify(d)
verify('TargetSupport')
with tempfile.TemporaryDirectory() as tmp:
    d = Path(tmp)
    env = os.environ | dict(PATH=f'{sdk}:{os.environ["PATH"]}', LEAN_PATH=':'.join(map(str,[d,*prefix])))
    for n in ['VCore','VersionForecast','VersionCases']:
        shutil.copyfile(here/(n+'.lean'), d/(n+'.lean'))
        subprocess.run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=d,env=env,check=True)
    subprocess.run([sdk/'leanchecker','VersionForecast'],cwd=d,env=env,check=True)
    src = args.original.resolve()
    record = json.loads((here/'results.json').read_text())
    data = bytearray(src.read_bytes())
    assert hashlib.sha256(data).hexdigest()==record['original_sha256']
    assert struct.unpack_from('<I',data,45664)==(14763,)
    struct.pack_into('<I',data,45664,14775)
    alias = d/'alias'
    alias.write_bytes(data)
    assert hashlib.sha256(data).hexdigest()==record['alias_sha256']
    for key,file in [('original',src),('alias',alias)]:
        actual = subprocess.check_output([sdk/'lean','--run','VersionCases.lean',file],cwd=d,env=env,text=True).strip()
        assert actual==record[key],actual
        print(key,actual)
