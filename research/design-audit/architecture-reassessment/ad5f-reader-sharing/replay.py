#!/usr/bin/env python3
"""Replay only the two current reader entry-point controls, with an existing VM tier."""
import argparse, hashlib, json, os, pathlib, subprocess, tempfile
p=argparse.ArgumentParser()
p.add_argument('--repo', required=True)
p.add_argument('--lib', required=True)
p.add_argument('--lean', required=True)
a=p.parse_args(); here=pathlib.Path(__file__).resolve().parent
fixture=json.loads((here/'fixture.json').read_text())
b=subprocess.check_output(['git','-C',a.repo,'show',fixture['input']])
assert len(b)==fixture['bytes'] and hashlib.sha256(b).hexdigest()==fixture['sha256']
# This checks the borrowed primary artifacts captured by the original control.
# It is not a fresh compilation/import-binding audit of the whole product.
for row in json.loads((here/'bindings.json').read_text())['modules']:
    stem=pathlib.Path(a.lib)/row['module'].replace('.','/')
    assert hashlib.sha256(stem.with_suffix('.olean').read_bytes()).hexdigest()==row['oleanSHA256'], row['module']
    source=stem.with_suffix('.lean')
    if source.exists():
        assert hashlib.sha256(source.read_bytes()).hexdigest()==row['selectedSourceSHA256'], row['module']
with tempfile.TemporaryDirectory(prefix='reader-sharing-replay-') as tmp:
    d=pathlib.Path(tmp); f=d/'upstream-i386'; f.write_bytes(b)
    leaf=d/'Compare.lean'; leaf.write_bytes((here/'Compare.lean').read_bytes())
    env=os.environ.copy(); env['LEAN_PATH']=a.lib
    r=subprocess.run([a.lean,'--run',str(leaf),str(f)],env=env,capture_output=True)
    assert r.returncode==0, r.stderr.decode(errors='replace')
    assert r.stdout==(here/'results.txt').read_bytes(),r.stdout.decode(errors='replace')
    print('PASS: current typed/class reader controls and exact archived output')
