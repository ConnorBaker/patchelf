#!/usr/bin/env python3
"""Validate the portable historical content and its committed current pin companion."""
from pathlib import Path
import gzip,hashlib,json
here=Path(__file__).resolve().parent
blob=(here/'content-ledger.json.gz').read_bytes();raw=gzip.decompress(blob)
i=json.loads((here/'integrity.json').read_text());d=json.loads(raw)
assert len(blob)==i['size'] and hashlib.sha256(blob).hexdigest()==i['sha256']
assert len(raw)==i['uncompressed'] and hashlib.sha256(raw).hexdigest()==i['uncompressed_sha256']
assert blob[4:8]==bytes(4), 'gzip timestamp must be zero'
p=here.parent/'release-branch-wp-20261119/release-tag-pins.json'
assert hashlib.sha256(p.read_bytes()).hexdigest()==d['historical_input_sha256']['release-tag-pins.json']
pins={r['tag']:r for r in json.loads(p.read_text())['rows']}
assert len(d['rows'])==len(pins)==i['total']==138
assert len({r['tag'] for r in d['rows']})==138
for r in d['rows']:
 p=pins[r['tag']]
 for k in ['commit','release_url','live_recheck_body_sha256']:assert r[k]==p[k],(r['tag'],k)
 if 'captured_body_sha256' in r:assert r['captured_body_sha256']==p['captured_body_sha256']
assert sum('historical_official_body_review' in r for r in d['rows'])==i['historical_rows']==137
assert sum('canonical_capture' in r for r in d['rows'])==i['manual_rows']==44
assert sum('per_release_design_assessment' in r for r in d['rows'])==i['design_assessments']==44
assert sum(bool(r.get('reviewer_content')) for r in d['rows'])==i['findings_tags']==31
print('PASS lossless ledger, deterministic gzip, 138 companion pins and captured coverage counts')
