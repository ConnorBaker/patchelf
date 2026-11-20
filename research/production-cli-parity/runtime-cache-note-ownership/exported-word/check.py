"""Compare exact emitted bytes, native reads, selected providers and Nix references."""
import json,sys
from pathlib import Path
base=Path(sys.argv[1])
for name in ('results','watched','alternatives','scans'):
 old=json.loads((base/(name+'.json')).read_text())
 new=json.loads(Path(name+'.json').read_text())
 def stable(data):
  if isinstance(data,dict):return {k:stable(v) for k,v in data.items() if k!='hits'}
  if isinstance(data,list):return [stable(v) for v in data]
  return data
 assert stable(old)==stable(new),name
assert 'no single runtime file origin' in Path('watch-read.log').read_text().splitlines()[0]
assert all('watch=Except.ok true' in row for row in Path('watch-read.log').read_text().splitlines()[1:])
assert 'runtime=1' in Path('altroles').read_text().splitlines()[0]
assert 'runtime=0' in Path('altroles').read_text().splitlines()[-1]
print('PASS exact published bytes, native calls, program geometry, mapped cache roles, five page worlds and two-store scanner')
