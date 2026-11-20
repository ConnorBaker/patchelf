import gzip,json,shutil,sys
from pathlib import Path
w=Path.cwd();packet=Path(sys.argv[1]);sys.path.insert(0,str(packet/'new-spelling'));from client import native
meta=json.loads(gzip.decompress((packet/'requests.json.gz').read_bytes()))['sources']
src=Path(meta['lib']['path']);provider=Path(meta['lib']['provider']);cli=Path(meta['cli']['path'])
a={}
for name in sys.argv[2:]:
  d=w/'guest'/Path(name).name;d.mkdir(parents=True,exist_ok=True)
  (d/'providers').mkdir(exist_ok=True);p=d/'providers'/provider.name
  if not p.exists():p.symlink_to(provider)
  artifact=d/src.name;shutil.copyfile(name,artifact);a[name]=native(artifact,'lib',provider,cli)
print(json.dumps(a))
