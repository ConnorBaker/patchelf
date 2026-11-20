"""Rebind the three inherited leaves and build the six new leaves on the selected four-root parent."""
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for name in ('proof','four','production','lean','out'):
    p.add_argument('--'+name,type=Path,required=True)
a=p.parse_args();a.out=a.out.resolve();a.out.mkdir(exist_ok=False)
here=Path(__file__).resolve().parent
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[a.out,a.four.resolve(),a.production.resolve()])))
pins=json.loads((here/'verification.json').read_text())['fresh']
for name,pin in pins.items():
    src=(a.proof if name in ('SonameProjection','SonameRelocations','StoredPathRole') else here)/(name+'.lean')
    text=src.read_text()
    if name=='SonameProjection':
        assert text.count('private theorem planned_read')==1
        text=text.replace('private theorem planned_read','theorem planned_read')
    out=a.out/(name+'.lean');out.write_text(text)
    assert hashlib.sha256(out.read_bytes()).hexdigest()==pin['source']
    subprocess.run([a.lean.resolve(),'-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                   cwd=a.out,env=env,check=True)
    assert hashlib.sha256((a.out/(name+'.olean')).read_bytes()).hexdigest()==pin['artifact']
