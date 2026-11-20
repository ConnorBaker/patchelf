"""Verify and build the fifteen optional sources using the frozen generic parent."""
from pathlib import Path
import hashlib,json,shutil,subprocess,sys
p,parent,base,lake,mathlib,out=map(lambda s:Path(s).resolve(),sys.argv[1:])
out.mkdir()
imports=out/'imports'
shutil.copytree(parent,imports)
j=json.loads((p/'sources.json').read_text())
assert hashlib.sha256((p/'sources.json').read_bytes()).hexdigest()=='ed85350019f06e9547e11c4cfca913e5e71140c1de5d4ab03542007cb6982702'
for name in j['order']:
    for f in imports.glob(name+'.*'):f.unlink()
for name in j['order']:
    v=j['modules'][name]
    source=(p if v['from_package'] else base)/v['file']
    assert hashlib.sha256(source.read_bytes()).hexdigest()==v['source_sha256']
    subprocess.run([sys.executable,p.parent/'trailing-path-removal/compile-leaf.py',out,name,source,lake,mathlib],check=True)
subprocess.run([sys.executable,p/'audit.py','--parent',parent.parent,'--geometry',out,'--joined',out,'--base',base,'--lake',lake,'--mathlib',mathlib,'--out',out],check=True)
