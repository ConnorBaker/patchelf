"""Run the installed-source election checks against the verified 9e proof."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ('sdk', 'product', 'proof', 'cli', 'lib'):
    parser.add_argument('--' + name, type=Path, required=True)
args = parser.parse_args()
packet = Path(__file__).resolve().parent
proof = args.proof.resolve()
build = proof / 'build'
product = args.product.resolve()
sdk = args.sdk.resolve()

def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

authority = '9e5495de182db9f7df58538016358a496d88cf9d'
report = json.loads(gzip.decompress((proof/'bindings.json.gz').read_bytes()))
assert report['authority'] == subprocess.check_output(
    ['git', '-C', product, 'rev-parse', 'HEAD'], text=True).strip() == authority
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [
    build, product/'.lake/build/lib/lean', product/'.lake/packages/Cli/.lake/build/lib/lean'])))
for name in ('SlotElection', 'InspectElection'):
    m = report['research'][name]
    assert digest(packet/(name+'.lean')) == digest(build/(name+'.lean')) == m['source']
    assert digest(build/(name+'.olean')) == m['olean']
requests = packet.parent/'controls'
pins = json.loads((requests/'manifest.json').read_text())['files']
for key, expected in [
        ('cli','099b6b11e5063e0dedf60106a73ce6267634182cbf6b41d888d660c07f4adb1d'),
        ('lib','e27c051675a415c142ea2fe83153350691d41c45a8dd17a8663da5b44341e690')]:
    f = getattr(args,key).resolve()
    req = requests/(key+'.request')
    assert digest(f) == expected and digest(req) == pins[req.name]
    out = subprocess.check_output([sdk/'bin/lean', '--run', 'InspectElection.lean', f, req], cwd=build, env=env)
    assert out == (packet/(key+'.expected')).read_bytes()
    print(f'{key}: {len(out.splitlines())} original and emitted role observations')
