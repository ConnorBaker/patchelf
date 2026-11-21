"""Run the same width replay on the exact joined source and compiler authority."""
import gzip
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
base = here.parent
def load(p):
    return json.loads(gzip.decompress(p.read_bytes()))
with tempfile.TemporaryDirectory(prefix='package-family-manifest-') as temporary:
    work = Path(temporary)
    for f in ('replay.py','cases.log'):
        shutil.copyfile(base / f, work / f)
    for f in base.glob('*.lean'):
        shutil.copyfile(f, work / f.name)
    shutil.copyfile(here / 'bindings.json.gz', work / 'bindings.json.gz')
    routes = load(base / 'routes.json.gz') | load(here / 'routes-delta.json.gz')
    (work / 'routes.json.gz').write_bytes(gzip.compress(json.dumps(routes,sort_keys=True).encode(),mtime=0))
    subprocess.run([sys.executable,work/'replay.py',*sys.argv[1:]],check=True)
