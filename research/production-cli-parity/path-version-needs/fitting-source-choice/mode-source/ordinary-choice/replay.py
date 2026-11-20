"""Compare the public ordinary file operation on original, rank-checked inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser()
p.add_argument('lean', type=Path)
p.add_argument('imports', help='Coherent Lean imports for the Flags revision being tested')
p.add_argument('receipt', type=Path, help='Shared-modes controls.json at 88cdd4c3')
p.add_argument('fixtures', type=Path, help='Regenerated fifteen originals for each mode')
p.add_argument('output', type=Path)
args = p.parse_args()
args.output.mkdir(exist_ok=False)
hash_file = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
env = dict(os.environ, LEAN_PATH=args.imports)
runner = Path(__file__).resolve().parent / 'Run.lean'
rows = []
for case in json.loads(args.receipt.read_text())['cases']:
    src = args.fixtures / Path(case['source']).name
    assert hash_file(src) == case['sourceSha']
    out = args.output / src.name
    out.write_bytes(b'output-sentinel\n')
    argv = list(case['argv'])
    argv[argv.index('--output') + 1] = str(out)
    argv[-1] = str(src)
    r = subprocess.run([args.lean, '--run', runner, *argv], env=env, capture_output=True, text=True)
    assert hash_file(src) == case['sourceSha']
    rows.append({'source': src.name, 'exit': r.returncode, 'stderr': r.stderr,
                 'output': hash_file(out), 'expected': case['nativeOutputSha']})
(args.output / 'results.json').write_text(json.dumps(rows, indent=2))
