#!/usr/bin/env python3
"""Overlay three reader sources on a verified public313 parent, rebuild affected root cone."""
import argparse,hashlib,json,os,pathlib,re,shutil,subprocess
p=argparse.ArgumentParser(description=__doc__)
for k in ['parent-bundle','parent-build','out','lake','mathlib']:p.add_argument('--'+k,type=pathlib.Path,required=True)
p.add_argument('--prepare-only',action='store_true');p.add_argument('--jobs',type=int,default=3);a=p.parse_args()
here=pathlib.Path(__file__).resolve().parent;sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();c=json.loads((here/'sources.json').read_text());u=a.parent_bundle.resolve()
assert sha(u/'manifest.json')==c['parent_manifest_sha256'],'wrong original parent313 manifest'
m=json.loads((u/'manifest.json').read_text());allmods={n:dict(v,path=u/v['file'])for n,v in m['modules'].items()}
for n,v in c['modules'].items():
 f=here/v['file'];assert sha(f)==v['sha256'];allmods[n]=dict(v,path=f)
for n,v in allmods.items():v['dependencies']=sorted(t for line in v['path'].read_text().splitlines()if re.match(r'^\s*import\s',line)for t in line.strip().split()[1:]if t in allmods)
seen=set()
def visit(n):
 if n not in seen:
  seen.add(n)
  for x in allmods[n]['dependencies']:visit(x)
visit(c['root']);b=a.out.resolve();(b/'sources').mkdir(parents=True,exist_ok=False);mods={}
for n in sorted(seen):
 v=allmods[n];f=b/'sources'/(n+'.lean');shutil.copyfile(v['path'],f);mods[n]={'file':'sources/'+n+'.lean','sha256':sha(f),'dependencies':v['dependencies'],'owned':None}
assert {n:v['sha256']for n,v in mods.items()}==c['selected_source_pins']
m.update(modules=mods,roots=[c['root']],main_modules=[c['root']]);(b/'manifest.json').write_text(json.dumps(m,indent=2)+'\n');assert sha(b/'manifest.json')==c['selected_manifest_sha256'];print(b,flush=True)
if not a.prepare_only:
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['INSERTION_FROZEN_BUNDLE']=str(b)
 subprocess.run(['python3',str(here/'source-reverse.py'),'--parent',str(a.parent_build.resolve()),'--lake',str(a.lake.resolve()),'--mathlib',str(a.mathlib.resolve()),'--jobs',str(a.jobs)],env=env,check=True)
