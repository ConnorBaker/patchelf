#!/usr/bin/env python3
import argparse,pathlib,json,gzip,hashlib,os,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('--sdk',required=True,type=pathlib.Path);p.add_argument('--imports',required=True,type=pathlib.Path);p.add_argument('--research',required=True,type=pathlib.Path);p.add_argument('--product',required=True,type=pathlib.Path);p.add_argument('--input',type=pathlib.Path);p.add_argument('--request',type=pathlib.Path);p.add_argument('--expected',type=pathlib.Path);p.add_argument('--old');p.add_argument('--live');a=p.parse_args();here=pathlib.Path(__file__).resolve().parent
records=json.load(gzip.open(here/'manifest.json.gz','rt'));fresh={x['module'] for x in records if x['mode']=='fresh'};sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for r in records:
 if r['module'] in fresh:continue
 rel=pathlib.Path(*r['module'].split('.')).with_suffix('.lean');src=a.research/rel
 if r['kind']=='product' and r['module'].startswith('Patchelf.'):src=a.product/rel
 if r['module'].startswith('Cli.'):src=a.product/'.lake/packages/Cli'/rel
 assert sha(src)==r['sourceSha256'],('parent source',r['module'])
 assert sha(a.imports/rel.with_suffix('.olean'))==r['artifactSha256'],('parent artifact',r['module'])
with tempfile.TemporaryDirectory(prefix='preserved-live-') as td:
 w=pathlib.Path(td);env={k:os.environ[k] for k in ['PATH','LC_ALL'] if k in os.environ};env['PATH']=str(a.sdk)+':'+env.get('PATH','');env['LEAN_PATH']=str(w)+':'+str(a.imports)
 for m in ['LiveReference','SourceQueries','D18FittingPublic','D18FittingRun','D18PublicCases']:
  raw=(here/(m+'.lean')).read_bytes();assert hashlib.sha256(raw).hexdigest()==next(x for x in records if x['module']==m)['sourceSha256'];(w/(m+'.lean')).write_bytes(raw)
  subprocess.run([a.sdk/'lean','-j1','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=w,env=env,check=True)
 for m in ['LiveReference','D18FittingRun']:subprocess.run([a.sdk/'leanchecker',m],cwd=w,env=env,check=True)
 for name in ['Controls','InspectDirect']:(w/(name+'.lean')).write_bytes((here/(name+'.lean')).read_bytes())
 subprocess.run([a.sdk/'lean','--run','Controls.lean'],cwd=w,env=env,check=True)
 if a.input:
  assert all([a.request,a.expected,a.old,a.live]);subprocess.run([a.sdk/'lean','-j1','--run','InspectDirect.lean',a.input,a.request,a.expected,a.old,a.live],cwd=w,env=env,check=True)
 print('PASS:222 retained source/artifact identities;5fresh modules;2kernel roots;4controls')
