#!/usr/bin/env python3
"""Reconstruct the joined research graph from its frozen source-transitive parent."""
import argparse,gzip,hashlib,json,os,subprocess,shutil
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--product',type=Path,required=True);p.add_argument('--parent-imports',type=Path,required=True);p.add_argument('--sdk',type=Path,required=True);p.add_argument('--stage',type=Path,required=True);p.add_argument('--verify-existing',type=Path);a=p.parse_args();here=Path(__file__).resolve().parent
G=json.loads(gzip.decompress((here/'sources.json.gz').read_bytes()));texts=json.loads(gzip.decompress((here.parent/'shared-modes/parent-research-sources.json.gz').read_bytes()));texts.update({q.stem:q.read_text()for q in (here.parent/'shared-modes/source').glob('*.lean')});texts.update({q.stem:q.read_text()for q in (here/'source').glob('*.lean')});cost=json.loads((here/'cost.json').read_text());retained={n for n,r in G.items() if r['category']=='research'}-set(json.loads((here/'affected.json').read_text()));H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();d=a.stage.resolve();(d/'source').mkdir(parents=True,exist_ok=True);(d/'lib').mkdir(exist_ok=True);(d/'logs').mkdir(exist_ok=True)
for n,r in G.items():
 rel=Path(*n.split('.'));f=(d/'source'/rel).with_suffix('.lean')
 if r['category']=='research':
  f.parent.mkdir(parents=True,exist_ok=True);f.write_text(texts[n]);assert H(f)==r['sourceSha'];root=a.verify_existing if a.verify_existing else a.parent_imports
  if n not in retained and not a.verify_existing:continue
 else:
  root=a.product if r['category']=='product' else a.product/'.lake/packages/Cli';f=(root/rel).with_suffix('.lean');assert H(f)==r['sourceSha'],n;root=root/'.lake/build/lib/lean'
 for ext,sha in r['facets'].items():
  src=Path(str(root/rel)+ext);assert H(src)==sha,(n,ext);dst=Path(str(d/'lib'/rel)+ext);dst.parent.mkdir(parents=True,exist_ok=True)
  if not dst.exists():dst.symlink_to(src.resolve())
 for rel,sha in r['sdk'].items():assert H(a.sdk/rel)==sha
# Rebuild every outer source reverse module against the selected parent.
env=os.environ.copy();env['LEAN_PATH']=str(d/'lib');env['PATH']=str(a.sdk/'bin')+':'+env['PATH'];done={n for n,r in G.items() if r['category']!='research' or n in retained or a.verify_existing}
while set(G)-done:
 group=sorted(n for n in G if n not in done and G[n]['direct'].keys()<=done);assert group,'dependency cycle'
 for n in group:
  rel=Path(*n.split('.'));run=subprocess.run([a.sdk/'bin/lean','-j1','-DwarningAsError=true','-o',(d/'lib'/rel).with_suffix('.olean'),(d/'source'/rel).with_suffix('.lean')],cwd=d/'source',env=env,capture_output=True,text=True);(d/'logs'/n).write_text(run.stdout+run.stderr);assert run.returncode==0,(n,run.stdout,run.stderr);done.add(n)
for n,r in G.items():
 for dep,facets in r['direct'].items():
  for ext,sha in facets.items():assert H(Path(str(d/'lib'/Path(*dep.split('.')))+ext))==sha,(n,dep,ext)
for root in ['ModePublication','FileCommand','RawMode']:
 obj=d/'lib'/(root+'.olean')
 if obj.is_symlink():
  original=obj.resolve();obj.unlink();shutil.copy(original,obj)
 run=subprocess.run([a.sdk/'bin/leanchecker',root],cwd=d/'source',env=env,capture_output=True,text=True);(d/'logs'/(root+'-kernel')).write_text(run.stdout+run.stderr);assert run.returncode==0,(root,run.stderr)
print(json.dumps({'verified_modules':len(G),'retained_pure':len(retained),'fresh':len(texts)-len(retained),'kernels':3,'scope':'all frozen facets and direct project/SDK bindings; actual literal/native controls recorded separately'}))
