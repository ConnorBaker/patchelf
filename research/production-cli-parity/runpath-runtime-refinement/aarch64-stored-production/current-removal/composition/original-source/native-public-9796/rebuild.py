"""Rebind the two selected role modules, new source-qualified native caller and known reverse clients."""
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('parent','production','cli-library','lean','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();q=Path(__file__).resolve().parent;a.out=a.out.resolve()
a.out.mkdir(exist_ok=False)
pins=json.loads((q/'verification.json').read_text())['fresh']
libs=[a.out.resolve(),a.parent.resolve()/'olean',a.production.resolve(),a.cli_library.resolve()]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
def source(name):
    path=q/(name+'.lean')
    if path.is_file():return path
    if name in ('NativeHeaderFrame','NativeExtents'):return q.parent/'native-section-separation'/(name+'.lean')
    return a.parent/(name+'.lean')
for name,pin in pins.items():
    path=a.out/(name+'.lean');shutil.copyfile(source(name),path)
    patch=q/(name+'.patch')
    if patch.is_file():
        with patch.open('rb') as stream:
            subprocess.run(['patch','-p1'],cwd=a.out,stdin=stream,check=True)
    assert hashlib.sha256(path.read_bytes()).hexdigest()==pin['source'],name
    subprocess.run([a.lean.resolve(),'-DwarningAsError=true','-o',name+'.olean',path.name],
                   cwd=a.out,env=env,check=True)
    assert hashlib.sha256(path.with_suffix('.olean').read_bytes()).hexdigest()==pin['artifact'],name
