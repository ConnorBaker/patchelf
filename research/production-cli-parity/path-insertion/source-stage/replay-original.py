"""Recheck the original production class proof using a source-consistent prebuilt patchelf."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--lean', required=True, type=Path)
parser.add_argument('--built-project', required=True, type=Path, help='selected 3b Lean project directory')
parser.add_argument('--result', required=True, type=Path, help='new disposable proof output directory')
parser.add_argument('--fixture', type=Path, action='append', default=[])
args = parser.parse_args()
here = Path(__file__).resolve().parent
receipt = json.loads((here / 'original-insert.json').read_text())
lean = args.lean.resolve()
project = args.built_project.resolve()
out = args.result.resolve()
out.mkdir(parents=True, exist_ok=False)
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(str(p) for p in (out, project/'.lake/build/lib/lean',
                                                   project/'.lake/packages/Cli/.lake/build/lib/lean'))
if not re.search(r'\bversion 4\.29\.1\b', subprocess.check_output([lean, '--version'], text=True)):
    raise SystemExit('expected Lean 4.29.1')
digest = lambda bs: hashlib.sha256(bs).hexdigest()
for row in receipt['source_replay']:
    name = row['module']
    data = (here.parent / row['path']).read_bytes()
    if digest(data) != row['source_sha256']:
        raise SystemExit(f'source digest mismatch: {name}')
    if name == 'Ordered':
        data = data.replace(b'import Patchelf.Elf.ClassPlacement\n', b'import OriginalFields\n', 1)
    if digest(data) != row['selected_sha256']:
        raise SystemExit(f'compiled-source digest mismatch: {name}')
    src = out / (name + '.lean')
    src.write_bytes(data)
    command = [lean, '-DwarningAsError=true', '-DmaxHeartbeats=200000', '-o', name+'.olean', src.name]
    with (out/(name+'.log')).open('w') as log:
        subprocess.run(command, cwd=out, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
audit = (out/'OriginalAudit.log').read_text()
found = {axiom.strip() for group in re.findall(r'depends on axioms: \[(.*?)\]', audit)
         for axiom in group.split(',') if axiom.strip()}
if any(len(re.findall(rf'^OWNED {mod} ', audit, re.M)) != receipt['audit'][mod]
       for mod in ('FinalClass', 'RetainedAtResult')) or found-set(receipt['audit']['allowed']):
    raise SystemExit('FinalClass declaration or axiom audit differs')
for fixture in args.fixture:
    fixture = fixture.resolve()
    expected = next((e for e in receipt['retained_controls'] if e['source_sha256'] == digest(fixture.read_bytes())), None)
    if expected is None:
        raise SystemExit(f'unknown retained control input: {fixture}')
    actual = subprocess.check_output([lean, '-DwarningAsError=true', '--run', 'RetainedMain.lean', fixture],
                                     cwd=out, env=env, text=True)
    if actual != expected['stdout'].replace(expected['source'],str(fixture)):
        raise SystemExit(f'retained control differs: {fixture}')
print(f"Checked {len(receipt['source_replay'])} research modules; results in {out}")
