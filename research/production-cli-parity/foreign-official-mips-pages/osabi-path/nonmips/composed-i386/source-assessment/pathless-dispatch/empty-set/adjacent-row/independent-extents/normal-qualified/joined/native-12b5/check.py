import gzip,json,sys
from pathlib import Path
d,a=map(Path,sys.argv[1:])
for name in ['dual','proof-overlap','direct','extents','ordinary','packages','fallback','diagnostics','debug','effects','guests','matrix']:
 actual=json.loads((d/(name+'.json')).read_bytes());expected=json.loads(gzip.decompress((a/(name+'.json.gz')).read_bytes()))
 assert actual==expected,name
assert all(json.loads(gzip.decompress((d/'suite.json.gz').read_bytes()))['same'].values())
