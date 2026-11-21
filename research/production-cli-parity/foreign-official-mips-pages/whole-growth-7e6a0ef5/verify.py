"""Verify the three all-script comparisons and their independently hashed cohorts."""
from collections import Counter
import gzip
import json
from pathlib import Path

p = Path(__file__).resolve().with_name('results.json.gz')
record = json.loads(gzip.decompress(p.read_bytes()))
lanes = record['lanes']
control = lanes['a0']
for label, lane in lanes.items():
    assert lane['manifest']['candidate_sha256'] == record['native'][label]
    assert lane['originalOfficial'] == control['originalOfficial']
    assert Counter(lane['originalOfficial'].values()) == {0: 65, 77: 9}
    assert lane['manifest']['cases'] == control['manifest']['cases']
    assert lane['manifest']['initial_fixture_sha256'] == control['manifest']['initial_fixture_sha256']
    assert lane['manifest']['tools'] == control['manifest']['tools']
    assert lane['local'] == control['local']
    assert Counter(lane['local'].values()) == {'PASS': 79, 'FAIL': 1, 'SKIP': 1}
    assert lane['exit'] == {'official': 0, 'invalid': 0, 'local': 1, 'revised60': 0, 'augmented61': 0}
    assert lane['property'] == 'done: 25 passed, 0 failed, 6 skipped, 31 attempts (seed=20261119)'
assert len(record['localScripts']) == 81
assert len(control['manifest']['initial_fixture_sha256']) == 63
assert len(record['ELFInputs']) == 58
assert len(record['unchangedELFInputsVsPreviousRun']) == 5
assert len(set(record['generatedHelloSHA'].values())) == 1
print('Matched 74 official and 81 historical local outcomes across three native executables.')
