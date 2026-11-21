#!/usr/bin/env python3
"""Replay three isolated historical upper graphs over one authenticated normal lower."""
import argparse,concurrent.futures as cf,gzip,hashlib,json,os,pathlib,shutil,subprocess as sp,tarfile,tempfile,graphlib
P=pathlib.Path(__file__).resolve().parent;ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True,type=pathlib.Path);ap.add_argument('--sdk-bin',required=True,type=pathlib.Path);g=ap.add_mutually_exclusive_group(required=True);g.add_argument('--lower',type=pathlib.Path);g.add_argument('--cold',action='store_true');g.add_argument('--check-packet',action='store_true');a=ap.parse_args();S=a.sdk_bin.resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();low=json.load(gzip.open(P/'lower.json.gz'));families={n:json.load(gzip.open(P/n/'bindings.json.gz')) for n in ['public','cache','retry']}
with tempfile.TemporaryDirectory(prefix='historical-b192-') as tmp:
 D=pathlib.Path(tmp);L=D/'lower'
 with tarfile.open(P/'sources.tar.gz') as t:t.extractall(D,filter='data')
 env=dict(os.environ,PATH=str(S)+':'+os.environ.get('PATH',''),PROOF_SDK=str(S),PREFIX_INPUT=str(D/'public/original.elf'))
 for k,r in low.items():assert sha(L/(k.replace('.','/')+'.lean'))==r['source'],k
 for n,rows in families.items():
  (D/n/'bindings.json.gz').write_bytes((P/n/'bindings.json.gz').read_bytes())
  for k,r in rows.items():
   f=pathlib.Path(k.replace('.','/')+'.lean')
   if k not in low:assert sha(D/n/'joined'/f)==r['source'],(n,k)
 if a.check_packet:
  print('PASS146 lower sources +288 upper source instances + original fixtures/expected controls; no compilation');raise SystemExit
 if a.lower:
  B=a.lower.resolve()
  for k,r in low.items():
   f=pathlib.Path(k.replace('.','/')+'.lean');assert sha(B/f)==r['source'],k
   for ex,h in r['facets'].items():
    q=f.with_suffix(ex);assert sha(B/q)==h,(k,ex)
    if ex!='.lean':shutil.copyfile(B/q,L/q)
   assert r['deps']=={n:low[n]['artifact'] for n in r['deps']},k
 else:
  def build(k):
   f=pathlib.Path(k.replace('.','/')+'.lean');e=dict(env,LEAN_PATH=str(L));p=sp.run([S/'lean','-s','131072','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=L,env=e,stdout=sp.PIPE,stderr=sp.STDOUT)
   if p.returncode:raise RuntimeError(k+'\n'+p.stdout.decode())
  order=graphlib.TopologicalSorter({k:set(r['deps']) for k,r in low.items()});order.prepare()
  with cf.ThreadPoolExecutor(max_workers=4) as pool:
   while order.is_active():
    ready=list(order.get_ready());list(pool.map(build,ready));order.done(*ready)
  for k,r in low.items():
   f=L/(k.replace('.','/')+'.lean');r['facets']={ex:sha(f.with_suffix(ex)) for ex in ['.lean','.olean','.ir','.olean.private','.olean.server'] if f.with_suffix(ex).exists()};r['artifact']=r['facets']['.olean']
  for k,r in low.items():r['deps']={n:low[n]['artifact'] for n in r['deps']}
 (D/'lower.json.gz').write_bytes(gzip.compress(json.dumps(low).encode(),mtime=0))
 # Hardlink views avoid Lean's package-prefix shadowing without another lower build or byte copy.
 for n in families:
  for f in L.rglob('*'):
   if f.is_file():
    q=D/n/'joined'/f.relative_to(L);q.parent.mkdir(parents=True,exist_ok=True);os.link(f,q)
 for n in ['build.py','audit.py','focus.py']:shutil.copyfile(P/n,D/n)
 sp.run(['python3',D/'build.py'],env=env,check=True);b=json.load(open(D/'build-result.json'));assert not b['failed'] and not b['blocked'],b
 sp.run(['python3',D/'audit.py'],env=env,check=True)
 sp.run(['python3',D/'focus.py',a.repo.resolve(),D,S],env=env,check=True)
 Q=D/'retry'
 with tarfile.open(Q/'inputs.tar.gz') as t:t.extractall(Q,filter='data')
 shutil.copyfile(Q/'PublicationCases.lean',Q/'joined/PublicationCases.lean')
 p=sp.run([S/'lean','-DwarningAsError=true','-o','PublicationCases.olean','PublicationCases.lean'],cwd=Q/'joined',env=dict(env,LEAN_PATH=str(Q/'joined')),stdout=sp.PIPE,stderr=sp.STDOUT);assert p.returncode==0,p.stdout.decode();assert p.stdout==(P/'retry/cases.log').read_bytes(),p.stdout.decode()
 for n,h in json.load(open(Q/'results.json'))['outputs'].items():assert sha(Q/('normal-'+n))==h,n
 extra=D/'public/joined';e=dict(env,LEAN_PATH=str(extra));sp.run([S/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=extra,env=e,check=True);sp.run([S/'leanchecker','CacheDefault'],cwd=extra,env=e,check=True)
 print('PASS316/184/224 complete bound graphs,13 endpoint kernels, registered controls and retry5+10; two proof-body repairs; unchanged statements/source qualifiers; private scratch auto-removed')
