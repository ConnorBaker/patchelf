"""Re-run the six actual native publication cases with --output."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse, subprocess, hashlib, json
p=argparse.ArgumentParser()
p.add_argument('binary',type=Path);p.add_argument('source',type=Path)
a=p.parse_args()
report=json.loads(Path(__file__).with_name('native.json').read_bytes())
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(a.binary)==report['binary'] and digest(a.source)==report['input']
with TemporaryDirectory() as d:
 for row in report['rows']:
  dst=Path(d)/(row['mode']+'-'+row['tag'])
  subprocess.run([a.binary,*(['--force-rpath'] if row['mode']=='force' else []),'--set-rpath',row['request'],'--output',dst,a.source],check=True)
  assert digest(dst)==row['output']
assert digest(a.source)==report['input']
print('six native output hashes match')
