#!/usr/bin/env python3
"""Require the baseline's full result on each candidate and report the C++ comparison."""
import gzip
import hashlib
import json
import sys
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def compare(baseline, reference, candidates):
    rows = baseline['cases']
    cpp = reference['cases']
    if set(rows) != set(cpp):
        raise ValueError('C++ and baseline cases differ')
    for result in [reference, *candidates]:
        if result['fixtures'] != baseline['fixtures'] or result['common_reader'] != baseline['common_reader']:
            raise ValueError('mixed package or comparison-reader revisions')
    mismatches = [n for n in rows if rows[n] != cpp[n]]
    fields = {k: sum(row[k] == cpp[n][k] for n,row in rows.items()) for k in next(iter(rows.values()))}
    for candidate in candidates:
        names = set(rows) | set(candidate['cases'])
        changes = sorted(n for n in names if rows.get(n) != candidate['cases'].get(n))
        if changes:
            raise ValueError(f"{candidate['editor']} differs from baseline on {changes}")
    return {
        'rows': len(rows),
        'baseline': baseline['editor'], 'reference': reference['editor'],
        'candidates_matching_every_field': [x['editor'] for x in candidates],
        'candidate_observations_sha256': sha(json.dumps(rows, sort_keys=True).encode()),
        'baseline_and_reference_completely_equal': len(rows) - len(mismatches),
        'baseline_and_reference_individually_equal': fields,
        'exit_status_equal': sum(row['command'][0] == cpp[n]['command'][0] for n,row in rows.items()),
        'differing_fields': {n: [k for k,v in rows[n].items() if v != cpp[n][k]] for n in mismatches},
    }


if __name__ == '__main__':
    if len(sys.argv) < 4:
        sys.exit('usage: compare.py BASELINE.json.gz UPSTREAM.json.gz CANDIDATE.json.gz ...')
    baseline, reference, *candidates = [read(Path(n)) for n in sys.argv[1:]]
    print(json.dumps(compare(baseline, reference, candidates), indent=2, sort_keys=True))
