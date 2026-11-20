"""Regenerate the native inputs using the pinned earlier control's format and C sources."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--out',type=Path,required=True)
parser.add_argument('--seed-writer',type=Path,required=True)
parser.add_argument('--cc',default='cc')
parser.add_argument('--objcopy',default='objcopy')
a = parser.parse_args()
work = a.out.resolve()
work.mkdir(parents=True,exist_ok=False)
env = {k:v for k,v in os.environ.items() if k in ('HOME','PATH','LC_ALL','LANG')}
source = (Path(__file__).resolve().parents[1]/'needed-substitution'/'replay.py').read_bytes()
assert hashlib.sha256(source).hexdigest() == 'b61fba090d8180793e1004d2d59abb92d2dcf0e123e40e93a4762f75b8d294f6'
# The pinned producer ends here, before any comparison writer or its SDK runs.
producer = source[source.index(b'def command('):source.index(b'swap=[(')]
exec(compile(producer,'pinned native fixture producer','exec'))
for flags in [('--set-rpath','$ORIGIN','--output','path-consumer','original-consumer'),
              ('--build-resolution-cache','--output','cached','path-consumer')]:
    subprocess.run([a.seed_writer.resolve(),*flags],cwd=work,check=True)
