import gzip,json,sys
from pathlib import Path
d,p=map(Path,sys.argv[1:])
def load(path):
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes())
for name in ('cache','edges','rows','redundant','transitive'):
    assert load(d/(name+'.json')) == load(p/(name+'.json.gz')),name
suite=load(d/'suite.json.gz')
assert all(suite['same'].values()) and suite['harness']==[0,0,0]
bound=load(d/'bindings.json.gz');frozen=load(p/'bindings.json.gz')
for part in ('revision','cli','sources','roots','objects','artifacts','native','size','summary'):
    assert bound[part]==frozen[part],part
for mod, row in bound['setups'].items():
    assert row['imports']==frozen['setups'][mod]['imports'] and row['isModule']==frozen['setups'][mod]['isModule'],mod
parent=load(p.parent/'native-b61d/cache.json.gz')
for key,r in load(d/'cache.json')['rows'].items():
    assert r['previous']==parent['rows'][key]['candidate'],key
