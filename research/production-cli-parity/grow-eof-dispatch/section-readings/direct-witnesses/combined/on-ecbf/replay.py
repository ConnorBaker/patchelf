#!/usr/bin/env python3
"""Strict source replay. --base reuses only fully authenticated ecbf144; omit for cold223."""
import argparse,concurrent.futures as cf,gzip,hashlib,json,os,pathlib,shutil,subprocess as sp,tarfile,tempfile,graphlib
P=pathlib.Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--sdk',required=True,type=pathlib.Path);ap.add_argument('--base',type=pathlib.Path);args=ap.parse_args();S=args.sdk.resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();expected=json.load(gzip.open(P/'public.json.gz'));prod=json.load(gzip.open(P/'product.json.gz'))
with tempfile.TemporaryDirectory(prefix='path-retry-ecbf-') as tmp:
 D=pathlib.Path(tmp);W=D/'work';W.mkdir();env=dict(os.environ,LEAN_PATH=str(W),PATH=str(S)+':'+os.environ.get('PATH',''))
 with tarfile.open(P/'sources.tar.gz') as t:t.extractall(W,filter='data')
 with tarfile.open(P/'inputs.tar.gz') as t:t.extractall(D,filter='data')
 for k,r in expected.items():assert sha(W/(k.replace('.','/')+'.lean'))==r['source'],k
 if args.base:
  B=args.base.resolve()
  for k,r in prod.items():
   f=pathlib.Path(k.replace('.','/')+'.lean');assert sha(B/f)==r['source'],k
   for ex,h in r['facets'].items():
    q=f.with_suffix(ex);assert sha(B/q)==h,(k,ex);shutil.copyfile(B/q,W/q)
   assert r['direct']=={n:prod[n]['facets']['.olean'] for n in r['direct']},k
 selected=set(expected)-(set(prod) if args.base else set());g={k:set(expected[k]['deps'])&selected for k in selected};order=graphlib.TopologicalSorter(g);order.prepare();done={}
 def build(k):
  f=pathlib.Path(k.replace('.','/')+'.lean');p=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=W,env=env,text=True,capture_output=True)
  if p.returncode:raise RuntimeError(k+'\n'+p.stdout+p.stderr)
  return k
 with cf.ThreadPoolExecutor(max_workers=4) as pool:
  while order.is_active():
   pending=list(order.get_ready());list(pool.map(build,pending));order.done(*pending)
 def audit(k):
  f=pathlib.Path(k.replace('.','/')+'.lean');deps={}
  for x in sp.check_output([S/'lean','--deps',f],cwd=W,env=env,text=True).splitlines():
   p=pathlib.Path(x)
   if p.is_relative_to(W):deps[str(p.relative_to(W).with_suffix('')).replace('/','.')]=sha(p)
  assert set(deps)==set(expected[k]['deps']),k
  if args.base and k in prod:assert deps==prod[k]['direct'],k
  return k,{'source':sha(W/f),'artifact':sha((W/f).with_suffix('.olean')),'deps':deps}
 with cf.ThreadPoolExecutor(max_workers=4) as pool:rows=dict(pool.map(audit,expected))
 assert all(rows[n]['artifact']==h for r in rows.values() for n,h in r['deps'].items())
 sp.run([S/'leanchecker','Patchelf.Main','OriginalCommand'],cwd=W,env=env,check=True)
 shutil.copyfile(P/'PublicationCases.lean',W/'PublicationCases.lean')
 p=sp.run([S/'lean','-DwarningAsError=true','-o','PublicationCases.olean','PublicationCases.lean'],cwd=W,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT);assert p.returncode==0,p.stdout
 assert p.stdout==(P/'cases.log').read_text(),p.stdout
 for n,h in json.load(open(P/'results.json'))['outputs'].items():assert sha(D/('normal-'+n))==h,n
 print(p.stdout,end='');print('PASS223 complete source/import bindings; two kernels; five commands/ten source checks; scratch auto-removed')
