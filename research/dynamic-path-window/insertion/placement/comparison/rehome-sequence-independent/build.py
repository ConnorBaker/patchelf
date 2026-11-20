"""Build the nine frozen leaves from both independently checked predecessor cuts."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,shutil,subprocess,sys
p=argparse.ArgumentParser()
for key in ['parent19','parent3','lake','mathlib','out']:p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args(); here=Path(__file__).resolve().parent;seq=here.parent/'rehome-relocation-roles/sequence'
manifest=json.loads((seq/'verification.json').read_text());nodes=json.loads(gzip.decompress((here/'dependencies.json.gz').read_bytes()))
expected={k:v for r in nodes.values() for k,v in r['deps'].items() if k not in manifest}
a.out.mkdir(); im=a.out/'imports';im.mkdir()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for n,req in expected.items():
    choices=[r/(n+'.olean') for r in (a.parent19,a.parent3) if (r/(n+'.olean')).exists()]
    assert choices and all(sha(f)==req for f in choices),n
    (im/(n+'.olean')).symlink_to(choices[0].resolve())
for n,v in manifest.items():
    f=seq/'sources'/(n+'.lean')
    assert sha(f)==v['source_sha256']
    subprocess.run([sys.executable,here.parent/'trailing-path-removal/compile-leaf.py',a.out,n,f,a.lake,a.mathlib],check=True)
    assert sha(im/(n+'.olean'))==v['artifact_sha256']
