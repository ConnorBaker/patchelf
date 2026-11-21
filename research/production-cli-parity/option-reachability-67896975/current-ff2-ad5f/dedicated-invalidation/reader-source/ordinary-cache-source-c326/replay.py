#!/usr/bin/env python3
"""Audit an exact compiler tier, replay its kernels and original-source controls.
The explicit imports operand must contain the archived, hash-matched facets;
this audits/replays existing products, and does not claim a cold compiler build.
"""
import argparse,gzip,hashlib,json,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--sdk',type=Path,required=True);p.add_argument('--imports',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--controls',action='store_true');a=p.parse_args()
D=Path(__file__).resolve().parent;a.out.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest();read=lambda n:json.load(gzip.open(D/n))
ledger=read('OrdinaryCacheSource-bindings.json.gz');sources=read('sources.json.gz');facets=read('facets.json.gz')
for n,r in ledger.items():
 assert sha(sources[n].encode())==r['source'],('source',n)
 q=a.imports.joinpath(*n.split('.'))
 for suffix,h in facets[n].items():assert sha(q.with_suffix(suffix).read_bytes())==h,('facet',n,suffix)
 for dep,h in r['deps'].items():assert sha(a.imports.joinpath(*dep.split('.')).with_suffix('.olean').read_bytes())==h,('binding',n,dep)
env=dict(os.environ,PATH=str(a.sdk)+':'+os.environ['PATH'],LEAN_PATH=str(a.imports))
for n in ['EraseAfterSource','OrdinaryCacheSource']:
 r=subprocess.run([str(a.sdk/'leanchecker'),n],env=env,capture_output=True,text=True);(a.out/(n+'.kernel.log')).write_text(r.stdout+r.stderr);assert r.returncode==0,(n,r.stderr)
fixtures=read('fixtures.json.gz');F=a.out/'fixtures';F.mkdir()
for n,r in fixtures.items():
 b=bytes.fromhex(r['bytes']);assert sha(b)==r['sha256'];(F/n).write_bytes(b)
if a.controls:
 args=[str(a.sdk/'lean'),'--run',str(D/'source/OrdinaryControls.lean')]+[str(F/n)for n in fixtures]
 r=subprocess.run(args,env=env,capture_output=True,text=True);(a.out/'controls.log').write_text(r.stdout+r.stderr);assert r.returncode==0,r.stderr
 lines=r.stdout.splitlines();assert len(lines)==8 and sum('source accepted;'in s for s in lines)==4,lines
 for line in lines:
  if 'source accepted;'in line:assert all(k+'=true'in line for k in ['actual dependency','publication','roles','final-linked','final-direct','cache-free','notes']),line
receipt=dict(project_modules=len(ledger),facets=sum(map(len,facets.values())),bindings=sum(len(r['deps'])for r in ledger.values()),sdk=subprocess.check_output([str(a.sdk/'lean'),'--version'],text=True).strip(),controls=a.controls)
(a.out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
