"""Trace the local inputs read by the selected historical patched-proof verifier."""
import os
from pathlib import Path
import runpy
import sys

here = Path(__file__).resolve().parent
repo = here.parents[3]
seen = set()


def record(path):
    if isinstance(path, (Path, str, bytes)):
        p = Path(os.fsdecode(path))
        if p.is_absolute() and p.is_relative_to(repo / 'research') and p.is_file():
            seen.add(p.resolve())


def observe(event, args):
    if event == 'open':
        record(args[0])
    if event == 'subprocess.Popen':
        for a in args[1]:
            record(a)


sys.addaudithook(observe)
program = here / 'replay.py'
api = runpy.run_path(str(program))
sys.argv = [str(program), '--release', 'retained-soname-file-proofs', *sys.argv[1:]]
api['main']()
for suffix in ('.py', '.json', '.lean', '.patch'):
    files = sorted(f for f in seen if f.suffix == suffix)
    print(suffix, len(files), sum(len(f.read_bytes().splitlines()) for f in files))
    for f in files:
        print(' ', f.relative_to(repo))
