#!/usr/bin/env python3
"""Audit the exact coherent closure, or rebuild all research on its bound product."""
import argparse, concurrent.futures, gzip, hashlib, json, os, shutil, subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for name in ['product','sdk','parent-packet']:p.add_argument('--'+name,type=Path,required=True)
p.add_argument('--verify-existing',type=Path)
p.add_argument('--stage',type=Path)
a=p.parse_args();D=Path(__file__).resolve().parent
assert bool(a.verify_existing)!=bool(a.stage),'select audit or fresh research rebuild'
H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
R=lambda n:Path(*n.split('.'))
load=lambda p:json.loads(gzip.decompress(p.read_bytes()))
C=load(D/'sources.json.gz');receipt=json.loads((D/'receipt.json').read_text());sdk=a.sdk.resolve();prod=a.product.resolve()
assert H(sdk/'bin/lean')==receipt['sdkLeanSha']
archive=a.parent_packet/'research-sources.json.gz';assert H(archive)==receipt['parentResearchArchiveSha']
sources=load(archive);sources['RetagValid']=(D.parent/'RetagValid.lean').read_text()
for n,r in C.items():
 if r['category']=='research':assert hashlib.sha256(sources[n].encode()).hexdigest()==r['sourceSha'],n
 else:
  home=prod if r['category']=='product' else prod/'.lake/packages/Cli'
  assert H((home/R(n)).with_suffix('.lean'))==r['sourceSha'],n
 for path,sha in r['sdk'].items():assert H(sdk/path)==sha,(n,path)
 for dep,fs in r['direct'].items():assert fs==C[dep]['facets'],(n,dep)
if a.verify_existing:
 lib=a.verify_existing.resolve()
else:
 stage=a.stage.resolve();assert not stage.exists(),'stage must not exist'
 (stage/'source').mkdir(parents=True);lib=stage/'lib';lib.mkdir();(stage/'log').mkdir()
 for n,r in C.items():
  if r['category']=='research':
   f=(stage/'source'/R(n)).with_suffix('.lean');f.parent.mkdir(parents=True,exist_ok=True);f.write_text(sources[n])
  else:
   home=prod if r['category']=='product' else prod/'.lake/packages/Cli'
   for ext,sha in r['facets'].items():
    f=Path(str(home/'.lake/build/lib/lean'/R(n))+ext);assert H(f)==sha,(n,ext)
    dest=Path(str(lib/R(n))+ext);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,dest)
 env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(sdk/'bin')+':'+os.environ['PATH']);done={n for n,r in C.items() if r['category']!='research'}
 def build(n):
  f=(stage/'source'/R(n)).with_suffix('.lean');out=(lib/R(n)).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
  for dep,fs in C[n]['direct'].items():
   for ext,sha in fs.items():assert H(Path(str(lib/R(dep))+ext))==sha,(n,dep,ext)
  run=subprocess.run([sdk/'bin/lean','-j1','-DwarningAsError=true','-DmaxHeartbeats=500000','--root='+str(stage/'source'),'-o',out,f],cwd=stage/'source',env=env,text=True,capture_output=True)
  (stage/'log'/n).write_text(run.stdout+run.stderr);assert run.returncode==0,n
  return n
 while set(C)-done:
  group=sorted(n for n in C if n not in done and set(C[n]['direct'])<=done);assert group
  with concurrent.futures.ThreadPoolExecutor(3) as pool:done.update(pool.map(build,group))
for n,r in C.items():
 for ext,sha in r['facets'].items():assert H(Path(str(lib/R(n))+ext))==sha,(n,ext)
for n,r in load(D/'fresh-compilation-records.json.gz').items():
 assert r['exit']==0 and r['sourceSha']==C[n]['sourceSha'] and r['facets']==C[n]['facets'] and r['bindings']==C[n]['direct'],n
print(json.dumps({'status':'PASS','nodes':len(C),'projectEdges':sum(len(r['direct']) for r in C.values()),'sdkEdges':sum(len(r['sdk']) for r in C.values()),'mode':'exact existing closure audit' if a.verify_existing else '119 fresh research modules'},sort_keys=True))
