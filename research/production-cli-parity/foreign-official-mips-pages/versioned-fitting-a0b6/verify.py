"""Validate the recorded ordinary and guest observations in this evidence packet."""
import gzip
import json
from collections import Counter
from pathlib import Path

root = Path(__file__).resolve().parent
def read(name):
    return json.loads(gzip.decompress((root / (name + '.json.gz')).read_bytes()))

fitting = read('fitting')
results = {(r['source'], r['op'], r['writer']): r for r in fitting['rows']}
assert len(results) == 87
for r in results.values():
    assert r['unchanged']
    if r['command'][0]:
        assert r['sentinel'] and r['absent']
for source in ['ordinary', 'be']:
    for operation in ['short', 'equal']:
        def get(writer):
            return results[source, operation, writer]
        assert get('baseline')['command'][0] == 1
        assert get('candidate')['outputSHA'] == get('upstream')['outputSHA']
        assert get('candidate')['readback'][1] == get('candidate')['request'] + '\n'
        if source == 'ordinary':
            assert [g[0] for g in get('candidate')['guest']] == [46,46]
for kind in ['provider', 'aux']:
    for pool in ['both', 'loaded', 'linked']:
        key = kind + '-' + pool
        assert results[key, 'equal', 'candidate']['command'][0] == 1
        assert results[key, 'compatible', 'candidate']['withProviders'][0] == 46
        assert results[key, 'equal', 'candidate']['originalGuest'][0] == 46
assert [g[0] for g in results['split', 'equal', 'candidate']['guest']] == [46,46]
for key in ['gnu-hash', 'verdef']:
    assert results[key, 'equal', 'candidate']['command'][0] == 1
    assert [g[0] for g in results[key, 'equal', 'upstream']['guest']] == [46,46]
debug = read('debugger')
assert len(debug) == 28
for r in debug:
    if r['writer'] != 'final':
        continue
    if r['source'].endswith('-ro'):
        assert r['command']['exit'] == 1 and not r.get('outputSHA')
        continue
    assert r['plain']['exit'] == r['late']['exit'] == r['relocated']['exit'] == 46
    observed = bytes.fromhex(r['late']['stderrHex'])
    assert len(observed) == 17
    if r['source'].endswith('-same-rw'):
        assert observed[3:7] == observed[13:] and observed[3:7] != b'IGIN'
    else:
        assert observed[:13] == b'$ORIGIN/libs\0'
suite = read('whole-suite')
assert Counter(r['exit'] for r in suite['official']['cases']) == {0:64,77:9}
assert suite['baseline']['cases'] == suite['official']['cases']
assert len(suite['sameHistoricalFixtures']) == 9
print('87 editor cases, 28 debugger cases, 73 configured upstream cases verified; see separate literal invalid and local receipts.')
