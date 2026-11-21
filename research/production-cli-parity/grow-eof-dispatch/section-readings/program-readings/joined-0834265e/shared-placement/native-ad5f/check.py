import gzip,json,sys
from pathlib import Path
d,p=map(Path,sys.argv[1:])
for n in ['growth','growing-guest','packages','dual']:
 actual=json.loads((d/(n+'.json')).read_bytes()); frozen=json.load(gzip.open(p/(n+'.json.gz'))); assert actual==frozen,n
suite=json.load(gzip.open(d/'suite.json.gz'));assert all(suite['same'].values())
b=json.load(gzip.open(d/'bindings.json.gz')); assert b['summary']['changedInputs']==['lean/Patchelf/Elf/GrowEOF.lean']
