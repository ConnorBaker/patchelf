#!/usr/bin/env python3
"""Compile pinned additive typed-row experiment against a verified185 source build."""
import argparse,hashlib,json,os,pathlib,shutil,subprocess,tempfile
p=argparse.ArgumentParser(description=__doc__)
for n in ['parent-bundle','parent-build','evidence','lake','mathlib']:p.add_argument('--'+n,required=True,type=pathlib.Path)
p.add_argument('--diagnostics',action='store_true',help='also compile scalar raw and added protection probes')
p.add_argument('--module',action='append',help='restrict new sources to named modules plus their additive dependencies')
p.add_argument('--jobs',type=int,default=3);a=p.parse_args();here=pathlib.Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
a.parent_bundle=a.parent_bundle.resolve();a.parent_build=a.parent_build.resolve();a.evidence=a.evidence.resolve();pm=a.parent_bundle/'manifest.json'
assert sha(pm)=='048d1a3bb190efe2ed1aa97bc2a93ecd0eebb4bcfcc9a81c6458a17f042fd070','wrong parent manifest'
m=json.loads(pm.read_text());old=json.loads((a.parent_build/'input-manifest.json').read_text());prior=json.loads((a.parent_build/'result.json').read_text());assert prior['status']=='pass';assert set(m['modules'])==set(old['modules'])==set(prior['sources'])
for n,v in m['modules'].items():
 assert sha(a.parent_bundle/v['file'])==v['sha256']==old['modules'][n]['sha256']==prior['sources'][n]['source_sha256'];assert sha(a.parent_build/'olean'/(n+'.olean'))==prior['sources'][n]['artifact_sha256']
c=json.loads((here/'sources.json').read_text());selected=set(c['primary']+(c['diagnostics']if a.diagnostics else[]))if not a.module else set(a.module)
def visit(n):
 assert n in c['modules'],n
 for d in c['modules'][n]['dependencies']:
  if d in c['modules']and d not in selected:selected.add(d);visit(d)
for n in list(selected):visit(n)
stage=pathlib.Path(tempfile.mkdtemp(prefix='typed-row-build-'));bundle=stage/'bundle';shutil.copytree(a.parent_bundle,bundle)
for n in sorted(selected):
 v=c['modules'][n];src=a.evidence/v['file'];assert sha(src)==v['sha256'],n;dst=bundle/'sources'/(n+'.lean');shutil.copyfile(src,dst);m['modules'][n]={k:v[k]for k in ['sha256','dependencies','owned']};m['modules'][n]['file']='sources/'+n+'.lean'
 if n not in m['roots']:m['roots'].append(n)
 if n in c['main_modules']and n not in m['main_modules']:m['main_modules'].append(n)
(bundle/'manifest.json').write_text(json.dumps(m,indent=2)+'\n');env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','TMPDIR','TMP','TEMP','LANG','LC_ALL','ELAN_HOME'}};env['INSERTION_FROZEN_BUNDLE']=str(bundle)
cmd=['python3',str(here/'source-reverse.py'),'--parent',str(a.parent_build),'--lake',str(a.lake),'--mathlib',str(a.mathlib),'--jobs',str(a.jobs)];print('Frozen source bundle '+str(bundle),flush=True);subprocess.run(cmd,env=env,check=True)
