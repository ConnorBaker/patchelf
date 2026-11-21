"""Compare complete ordered outcomes with the archived normal process observations."""
import gzip
import json
import sys
from pathlib import Path

stage, archived = map(Path, sys.argv[1:])
for n in ('cache', 'edges', 'redundant', 'dual', 'packages', 'growth', 'growing-guest'):
    wanted = json.load(gzip.open(archived / (n + '.json.gz')))
    assert json.loads((stage / (n + '.json')).read_bytes()) == wanted, n
suite = json.load(gzip.open(stage / 'suite.json.gz'))
assert all(suite['same'].values()) and suite['harness'] == [0, 0, 0]
bindings = json.load(gzip.open(stage / 'bindings.json.gz'))
frozen = json.load(gzip.open(archived / 'bindings.json.gz'))
for part in ('revision', 'cli', 'sources', 'roots', 'objects', 'artifacts', 'native', 'size', 'summary'):
    assert bindings[part] == frozen[part], part
for mod, row in bindings['setups'].items():
    assert row['imports'] == frozen['setups'][mod]['imports'], mod
    assert row['isModule'] == frozen['setups'][mod]['isModule'], mod
assert json.loads((stage / 'census.json').read_bytes()) == json.loads((archived / 'census.json').read_bytes())
