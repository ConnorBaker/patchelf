"""Verify the previously emitted eight files against recorded guest behavior."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('files', type=Path)
p.add_argument('kit', type=Path)
args = p.parse_args()
package = Path(__file__).resolve().parent
kit = args.kit.resolve()
invent = json.loads((package/'receipt.json').read_bytes())
for name, expected in invent['tools'].items():
    assert hashlib.sha256((kit/name).read_bytes()).hexdigest() == expected
for row in json.loads((package/'guests.json').read_bytes()):
    name = row['source']
    if name.endswith(('.base','.sole')):
        source, strategy = name.rsplit('.',1)
        expected = invent['files'][source][strategy]['sha']
    else:
        expected = invent['files'][name]['source']
    file = (args.files/name).resolve()
    assert hashlib.sha256(file.read_bytes()).hexdigest() == expected
    env = {'PATH':os.defpath,'LC_ALL':'C'}
    if row['eager']:
        env['LD_BIND_NOW'] = '1'
    r = subprocess.run([kit/'qemu-i386-static',kit/'ld-linux.so.2','--inhibit-cache',
                        '--library-path',kit,file],capture_output=True,text=True,env=env)
    assert (r.returncode,r.stdout,r.stderr) == (row['status'],row['stdout'],row['stderr'])
print('All 16 guest observations matched.')
