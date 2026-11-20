"""Run the D18 public source qualifier with the frozen SDK and proof imports."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
from subprocess import run
from time import monotonic

p = ArgumentParser(description=__doc__)
for name in ('lean', 'imports', 'nix', 'aliases', 'lib-request', 'marked', 'no-path', 'output'):
    p.add_argument('--' + name, required=True, type=Path)
p.add_argument('--jobs', type=int, default=2)
a = p.parse_args()
out = a.output.resolve()
out.mkdir(parents=True, exist_ok=True)
driver = Path(__file__).resolve().parent.parent/'source'/'D18PublicCases.lean'
live = 'nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb'
cli = 'llaxmad0fxwg9a2izaw7bid76lnrnqcl'
lib = 'sdfjjsa4m5m5pddbg7qqd7zymszfpnm3'
cases = [('cli', a.nix/'cli/source', a.nix/'cli/request', [cli, live]),
         ('lib', a.nix/'lib/source', a.nix/'lib/request', [lib, live]),
         ('marked', a.marked, a.nix/'cli/request', [cli, live])]
cases += [(k, a.aliases/k/'original', a.lib_request, []) for k in ('equal-before','gap','changed','nul')]

cases += [('no-path', a.no_path, a.lib_request, [])]

def digest(f):
    return sha256(f.read_bytes()).hexdigest()

def one(case):
    name, src, txt, keys = case
    args = [str(a.lean), '-j1', '-DwarningAsError=true', '--run', str(driver), str(src), str(txt), *keys]
    begin = monotonic()
    proc = run(args, env=dict(os.environ, LEAN_PATH=str(a.imports)), capture_output=True, text=True)
    row = {'case': name, 'source_sha256': digest(src), 'request_sha256': digest(txt),
           'keys': keys, 'exit': proc.returncode, 'stdout': proc.stdout.strip(),
           'stderr': proc.stderr.strip(), 'elapsed_sec': round(monotonic()-begin, 3)}
    (out/(name+'.json')).write_text(json.dumps(row, indent=2)+'\n')
    print(name, row['exit'], row['stdout'], row['stderr'], flush=True)
    return row

with ThreadPoolExecutor(max_workers=a.jobs) as ex:
    rows = list(ex.map(one,cases))
(out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
if any(row['exit'] for row in rows):
    raise SystemExit('one or more qualifier executions failed')
for row in rows:
    positive = row['case'] not in ('changed','no-path')
    if row['stdout'].startswith('public runFlags') != positive:
        raise SystemExit('unexpected public source admission for '+row['case'])
