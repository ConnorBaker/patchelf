"""Replay the public constructor on rebuilt controls. Use a fresh output directory."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for option in ('stage', 'fixtures', 'output', 'mathlib', 'lake'):
    parser.add_argument('--'+option, required=True, type=Path)
args = parser.parse_args()
args.output.mkdir()
cases = [
    ('ascii-rebuilt', 262176, 'strings', True),
    ('ascii-rebuilt', 262175, 'strings', False),
    ('ascii-rebuilt', 262176, 'pool', False),
    ('version-rebuilt', 262176, 'strings', True),
    ('version-rebuilt', 262175, 'strings', False),
    ('opaque-rebuilt', 262176, 'strings', False),
    ('opaque-rebuilt', 16842783, 'strings', False),
    ('opaque-rebuilt', 16842784, 'strings', True),
    ('renumbered', 262176, 'strings', True),
    ('alias-rebuilt', 262176, 'strings', True),
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def replay(case):
    name, budget, mode, expected = case
    source = args.fixtures / (name+'.elf')
    target = args.output / f'{name}-{mode}-{budget}.elf'
    proc = subprocess.run(
        [args.lake, 'env', 'lean', '-DmaxHeartbeats=200000', '--run',
         args.stage/'RunBacking.lean', source, target, '65536', str(budget), mode],
        env=dict(os.environ, LEAN_PATH=str(args.stage/'imports')),
        cwd=args.mathlib, capture_output=True, text=True, timeout=120)
    return dict(input=name, input_sha256=digest(source), page=65536, budget=budget, mode=mode,
                exit=proc.returncode, diagnostic=(proc.stdout+proc.stderr).strip(),
                expected_success=expected, size=target.stat().st_size if target.exists() else None,
                output_sha256=digest(target) if target.exists() else None)

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as executor:
    rows = list(executor.map(replay, cases))
(args.output/'cases.json').write_text(json.dumps(rows, indent=2)+'\n')
for row in rows:
    success = row['expected_success']
    if row['exit'] != int(not success) or (row['size'] is not None) != success:
        raise SystemExit(str(row))
    if success and row['size'] > row['budget']:
        raise SystemExit(str(row))
