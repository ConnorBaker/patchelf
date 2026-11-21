#!/usr/bin/env python3
"""Replay three isolated historical upper graphs over one authenticated normal lower."""
import argparse,concurrent.futures as cf,gzip,hashlib,json,os,pathlib,shutil,subprocess as sp,tarfile,tempfile,graphlib
P=pathlib.Path(__file__).resolve().parent;ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True,type=pathlib.Path);ap.add_argument('--sdk-bin',required=True,type=pathlib.Path);g=ap.add_mutually_exclusive_group(required=True);g.add_argument('--lower',type=pathlib.Path);g.add_argument('--check-packet',action='store_true');a=ap.parse_args();S=a.sdk_bin.resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();low=json.load(gzip.open(P/'lower.json.gz'));families={n:json.load(gzip.open(P/n/'bindings.json.gz')) for n in ['public','cache','retry']}
with tempfile.TemporaryDirectory(prefix='historical-c5b-') as tmp:
 D=pathlib.Path(tmp);L=D/'lower'
 with tarfile.open(P.parent/'joined-c5b5a9143/sources.tar.gz') as t:t.extractall(D,filter='data')
 # Only three shipping files changed. Recover their exact successor versions from Git.
 for k in ['Patchelf.CLI.Flags','Patchelf.Elf.OrderedAdd','Patchelf.Elf.DirectRemoval']:
  f=pathlib.Path(k.replace('.','/')+'.lean')
  (L/f).write_bytes(sp.check_output(['git','-C',a.repo,'show','ceeccc32e09d31d8a2d84a4bc87a138b0ee14b94:lean/'+str(f)]))
 sp.run(['patch','--silent','-p1','-i',P/'cache/source.patch'],cwd=D/'cache/joined',check=True)
 env=dict(os.environ,PATH=str(S)+':'+os.environ.get('PATH',''),PROOF_SDK=str(S),PREFIX_INPUT=str(D/'public/original.elf'))
 for k,r in low.items():assert sha(L/(k.replace('.','/')+'.lean'))==r['source'],k
 for n,rows in families.items():
  (D/n/'bindings.json.gz').write_bytes((P/n/'bindings.json.gz').read_bytes())
  for k,r in rows.items():
   f=pathlib.Path(k.replace('.','/')+'.lean')
   if k not in low:assert sha(D/n/'joined'/f)==r['source'],(n,k)
 if a.check_packet:
  print('PASS all lower and upper source digests');raise SystemExit
 if a.lower:
  B=a.lower.resolve()
  for k,r in low.items():
   f=pathlib.Path(k.replace('.','/')+'.lean')
   if k=='Patchelf.Elf.PathRoleRequest' and not (B/f).exists():continue
   assert sha(B/f)==r['source'],k
   for ex,h in r['facets'].items():
    q=f.with_suffix(ex);assert sha(B/q)==h,(k,ex)
    if ex!='.lean':shutil.copyfile(B/q,L/q)
   assert r['deps']=={n:low[n]['artifact'] for n in r['deps']},k
  k='Patchelf.Elf.PathRoleRequest';f=pathlib.Path(k.replace('.','/')+'.lean')
  if not (L/f.with_suffix('.olean')).exists():
   sp.run([S/'lean','-DwarningAsError=true','-o',f.with_suffix('.olean'),f],cwd=L,env=env|{'LEAN_PATH':str(L)},check=True)
  assert all(sha(L/f.with_suffix(e))==h for e,h in low[k]['facets'].items())
 (D/'lower.json.gz').write_bytes(gzip.compress(json.dumps(low).encode(),mtime=0))
 # Hardlink views avoid Lean's package-prefix shadowing without another lower build or byte copy.
 for n in families:
  for f in L.rglob('*'):
   if f.is_file():
    q=D/n/'joined'/f.relative_to(L);q.parent.mkdir(parents=True,exist_ok=True);os.link(f,q)
 for n in ['build.py','audit.py','focus.py']:shutil.copyfile(P.parent/'joined-c5b5a9143'/n,D/n)
 sp.run(['python3',D/'build.py'],env=env,check=True);b=json.load(open(D/'build-result.json'));assert not b['failed'] and not b['blocked'],b
 for n in families:shutil.copyfile(P.parent/'joined-c5b5a9143'/n/'bindings.json.gz',D/n/'previous.json.gz')
 sp.run(['python3',D/'audit.py'],env=env,check=True)
 sp.run(['python3',D/'focus.py',a.repo.resolve(),D,S],env=env,check=True)
 for n in families:
  assert json.load(gzip.open(D/n/'final.json.gz'))==families[n],n
 Q=D/'retry'
 with tarfile.open(Q/'inputs.tar.gz') as t:t.extractall(Q,filter='data')
 shutil.copyfile(Q/'PublicationCases.lean',Q/'joined/PublicationCases.lean')
 p=sp.run([S/'lean','-DwarningAsError=true','-o','PublicationCases.olean','PublicationCases.lean'],cwd=Q/'joined',env=dict(env,LEAN_PATH=str(Q/'joined')),stdout=sp.PIPE,stderr=sp.STDOUT);assert p.returncode==0,p.stdout.decode();assert p.stdout==(P/'retry/retry-controls.log').read_bytes(),p.stdout.decode()
 for n,h in json.load(open(Q/'results.json'))['outputs'].items():assert sha(Q/('normal-'+n))==h,n
 extra=D/'public/joined';e=dict(env,LEAN_PATH=str(extra));sp.run([S/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=extra,env=e,check=True);sp.run([S/'leanchecker','CacheDefault'],cwd=extra,env=e,check=True)
 print('PASS three command graphs, kernels and controls')
