"""python3 check-controls.py REPO LEAN_SDK VERIFIED_WORK FROZEN_BINARY"""
from pathlib import Path
import subprocess, sys, os, gzip, hashlib, json
here=Path(__file__).resolve().parent
repo,sdk,work,binary=(Path(x).resolve() for x in sys.argv[1:])
inputs=work/'fixtures';published=work/'certified';native=work/'native'
for d in (inputs,published):d.mkdir(exist_ok=True)
src=work/'src'
old='b33f57b1:research/production-cli-parity/nix-occupied-version-slot/interior-application/table-placement/original-gap/'
def fetch(p):return subprocess.check_output(['git','-C',repo,'show',old+p])
def sha(b):return hashlib.sha256(b).hexdigest()
rows=json.loads(fetch('controls.json'));stream=gzip.decompress(fetch('fixtures.bin.gz'))
paths=[];i=0
for j,row in enumerate(rows):
    b=stream[i:i+row['bytes']];i+=len(b)
    assert sha(b)==row['source'];p=inputs/f'input-{j}.elf';p.write_bytes(b);paths.append(p)
assert i==len(stream)
env={**os.environ,'LEAN_PATH':str(work/'lib'),'GROWING_CERTIFIED_OUTPUT':str(published)}
log=subprocess.check_output([sdk/'bin/lean','--run','PublicCases.lean',*paths],env=env,cwd=src,text=True)
print(log,end='')
expected=(here/'logs/public-cases').read_text()
assert expected==log
live=json.loads(subprocess.check_output([sys.executable,here/'native.py',binary,inputs,native]))
comparison=json.loads((here/'logs/native.json').read_text());assert live==comparison
for j in [0,1,2,3,6]:
    actual=(published/f'{j}.elf').read_bytes()
    assert actual==(native/f'{j}-0.elf').read_bytes()==(native/f'{j}-1.elf').read_bytes()
for j in [4,5,7]:assert not (published/f'{j}.elf').exists()
(src/'Adverse.lean').write_bytes((here/'controls/Adverse.lean').read_bytes())
result=subprocess.check_output([sys.executable,here/'controls/intervene.py',inputs,published,work/'interventions',src,sdk/'bin/lean'],env=env,text=True)
print(result,end='')
print('PASS eight source enrollments, sixteen native runs and eighteen single-byte interventions')
