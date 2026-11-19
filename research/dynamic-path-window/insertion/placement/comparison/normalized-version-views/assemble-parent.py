"""Materialize the exact212 parent from the tracked185 archive and committed optional overlays."""
from pathlib import Path
import argparse,gzip,hashlib,json,tarfile
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--archive',required=True,type=Path)
p.add_argument('--out',required=True,type=Path)
a=p.parse_args();here=Path(__file__).resolve().parent;sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(a.archive.read_bytes())=='21c61a4dcf8be66dce89f9fc780893a6bc627c6d89ebc7dcfeb2d8a534af3d06'
pins=json.loads((here/'pins.json').read_text());m=json.loads(gzip.decompress((here/'parent-manifest.json.gz').read_bytes()))
overdir=here.parent/'named-path-discovery';over=json.loads((overdir/'sources.json').read_text())['modules']
a.out.mkdir(exist_ok=False);(a.out/'sources').mkdir()
with tarfile.open(a.archive)as tar:
 builder=tar.extractfile('insertion-reproduction/build.py').read();assert sha(builder)==pins['parent_builder']
 (a.out/'build.py').write_bytes(builder)
 assert set(m['modules'])==set(pins['parent']) and len(m['modules'])==212
 for name,v in m['modules'].items():
  if name in over:
   entry=over[name];body=(overdir/entry['file']).read_bytes();assert sha(body)==entry['sha256']
  else:body=tar.extractfile('insertion-reproduction/sources/'+name+'.lean').read()
  assert sha(body)==pins['parent'][name]==v['sha256'],name
  assert v['file']=='sources/'+name+'.lean'
  (a.out/v['file']).write_bytes(body)
(a.out/'manifest.json').write_text(json.dumps(m,indent=2)+'\n')
print('PASS exact212 parent assembly; no Lean compilation performed: '+str(a.out))
