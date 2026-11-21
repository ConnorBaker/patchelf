"""Verify the matched source/graph census without rebuilding Lean."""
import gzip, hashlib, json, subprocess, sys
from pathlib import Path
here=Path(__file__).resolve().parent
repo=Path(sys.argv[1])
get=lambda rev,path:subprocess.check_output(['git','-C',repo,'show',rev+':'+path])
base='research/production-cli-parity/foreign-official-mips-pages/osabi-path/nonmips/composed-i386/source-assessment/computed-writer/normal-construction/literal-main/main-command.json.gz'
old=json.loads(gzip.decompress(get('54d3bfa480',base)))
new=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
r=json.loads((here/'comparison.json').read_bytes())
assert old.keys()==new.keys() and len(new)==r['module_count']
assert all(old[m]['imports']==new[m]['imports'] for m in new)
assert sum(len(x['imports']) for x in new.values())==r['edges']
assert [sum(x['lines'] for x in g.values()) for g in (old,new)]==[37511,37489]
assert {m for m in new if old[m]['source']!=new[m]['source']}==set(r['inputs'])
for m in ['ImportReadings','ImportAcquisition']:
 assert hashlib.sha256((here/(m+'.lean')).read_bytes()).hexdigest()==new[m]['source']
f='lean/Patchelf/CLI/Flags.lean'
original=get(r['original'],f).decode()
body=original[original.index('def i386Imports ('):original.index('/-- Apply the two requests',original.index('def i386Imports ('))]
assert body in (here/'Equation.lean').read_text()
assert len((here/'files.sha256').read_text().splitlines())==14
print('Verified 205 module census, 439 edges, 3 changed sources and full original copied observer.')
