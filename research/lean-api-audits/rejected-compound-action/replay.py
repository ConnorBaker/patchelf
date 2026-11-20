#!/usr/bin/env python3
"""Replay only this additive comparison against a supplied coherent product graph."""
import argparse, hashlib, json, os, pathlib, shutil, subprocess, tarfile
p=argparse.ArgumentParser()
p.add_argument('--lean',required=True,type=pathlib.Path)
p.add_argument('--product-source',required=True,type=pathlib.Path,help='exact pinned lean/ source root')
p.add_argument('--lean-path',required=True,help='complete coherent compiled product + external Cli roots')
p.add_argument('--output',required=True,type=pathlib.Path)
a=p.parse_args(); here=pathlib.Path(__file__).resolve().parent
cost=json.loads((here/'cost.json').read_text())
manifest=json.loads((here/'manifest.json').read_text())
for name,digest in manifest['members'].items():
 assert hashlib.sha256((here/name).read_bytes()).hexdigest()==digest, name
for name,digest in cost['source_sha256'].items():
 assert hashlib.sha256((a.product_source/name).read_bytes()).hexdigest()==digest, name
out=a.output.resolve(); out.mkdir(parents=True,exist_ok=False)
for f in here.glob('*.lean'):shutil.copy2(f,out/f.name)
with tarfile.open(here/'fixtures.tar.gz') as t:t.extractall(out,filter='data')
for name,digest in manifest['fixture_members'].items():
 assert hashlib.sha256((out/name).read_bytes()).hexdigest()==digest, name
env=dict(os.environ);env['LEAN_PATH']=str(out)+os.pathsep+a.lean_path
commands=[['Action.lean','-o','Action.olean'],['Laws.lean']]+[['--run',n+'.lean'] for n in ['Cases','Controls','Multi']]
results=[]
for i,args in enumerate(commands):
 r=subprocess.run([str(a.lean.resolve()),*args],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (out/f'{i}.log').write_bytes(r.stdout)
 results.append({'args':args,'status':r.returncode,'log_sha256':hashlib.sha256(r.stdout).hexdigest()})
 if r.returncode:raise SystemExit(r.stdout.decode(errors='replace'))
(out/'replay.json').write_text(json.dumps({'production':cost['base'],'commands':results,'scope':'five additive research compilations/runs, inherited coherent product graph'},indent=2)+'\n')
print('PASS: laws; seven emitted-file readings; duplicate/order checks; nine source goal cases')
