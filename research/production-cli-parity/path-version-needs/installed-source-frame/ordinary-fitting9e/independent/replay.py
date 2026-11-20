#!/usr/bin/env python3
"""Read-only replay of the exact source-qualified pure ordinary caller."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, subprocess, time
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean', required=True)
p.add_argument('--imports', required=True)
p.add_argument('--driver', type=pathlib.Path, required=True)
p.add_argument('--driver-sha256', default='06dac4a8b1b0006eefdb0465a7bf6a311e79e265dfa9f5e870c54aaa67040a21')
p.add_argument('--case', nargs=4, action='append', required=True,
               metavar=('LABEL', 'ORIGINAL', 'REQUEST_FILE', 'NATIVE_TARGET'))
p.add_argument('--report', type=pathlib.Path, required=True)
a = p.parse_args()
assert hashlib.sha256(a.driver.read_bytes()).hexdigest() == a.driver_sha256
assert not a.report.exists(), 'preserve existing receipts'
env = os.environ.copy()
env['LEAN_PATH'] = a.imports

def run(c):
    label, src, request, target = c
    files = [str(a.driver), src, request, target]
    pins = {f: hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest() for f in files}
    argv = [a.lean, '-j1', '-DwarningAsError=true', '--run', *files]
    start = time.monotonic()
    r = subprocess.run(argv, env=env, capture_output=True, text=True)
    assert pins == {f: hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest() for f in files}
    return dict(label=label, argv=argv, pins=pins, returncode=r.returncode,
                elapsed=time.monotonic()-start, stdout=r.stdout, stderr=r.stderr)

with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    results = list(pool.map(run, a.case))
a.report.write_text(json.dumps(results, indent=2) + '\n')
print(json.dumps(results, indent=2))
