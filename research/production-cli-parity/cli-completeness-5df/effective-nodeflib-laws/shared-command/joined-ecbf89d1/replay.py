"""Rebind both historical public graphs on an authenticated joined lower."""
import argparse, gzip, hashlib, json, os, subprocess as sp, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
pa=argparse.ArgumentParser(description=__doc__)
for k in ['repo','sdk-bin','lower']:pa.add_argument('--'+k,type=Path,required=True)
a=pa.parse_args();r=a.repo.resolve();sdk=a.sdk_bin.resolve();lower=a.lower.resolve();here=Path(__file__).resolve().parent
pfx='research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command'
cache='research/production-cli-parity/option-reachability-67896975/current-ff2-ad5f/dedicated-invalidation/reader-source/ordinary-cache-source-c326'
git=lambda rev,p:sp.check_output(['git','-C',r,'show',rev+':'+p])
read=lambda p:json.load(gzip.open(p))
sha=lambda b:hashlib.sha256(b).hexdigest()
with tempfile.TemporaryDirectory(prefix='joined-flag-public-')as tmp:
 d=Path(tmp);p=d/'public';c=d/'cache';p.mkdir();(c/'joined').mkdir(parents=True);(d/'historical').mkdir()
 (d/'historical/ledger.gz').write_bytes(gzip.compress(b'{}'))
 (d/'lower.gz').write_bytes((here/'normal.json.gz').read_bytes())
 for k,v in read(d/'lower.gz').items():
  f=Path(k.replace('.','/'))
  for ex,h in {'.lean':v['source'],**v['facets']}.items():assert sha((lower/f).with_suffix(ex).read_bytes())==h,(k,ex)
 for label,q in [('public',p),('cache',c)]:
  (q/'prior.gz').write_bytes(git('443aaa3c',pfx+'/on-c92c8d14/'+('cache/' if label=='cache'else '')+'bindings.json.gz'))
  (q/'adapters.json').write_bytes((here/label/'adapters.json').read_bytes())
 (p/'original.elf').write_bytes(git('2b4b49d3','tests/no-rpath-prebuild/no-rpath-i386'))
 (p/'sources.py').write_bytes(git('2fdd9b70',pfx+'/on-c326/sources.py'))
 sp.run([sys.executable,p/'sources.py',r,p],check=True)
 sources=json.loads(gzip.decompress(git('200d089c4',cache+'/sources.json.gz')))
 for k,v in read(c/'prior.gz').items():
  if k.startswith(('Patchelf.','Cli.')):continue
  s=sources[k]
  if k=='FilePrefix':s=s.replace('  dsimp only\n','  dsimp only\n  simp only [foreign]\n')
  assert sha(s.encode())==v['source'],k;(c/'joined'/(k+'.lean')).write_text(s)
 for q in [p,c]:
  sp.run(['patch','--batch','-p1','-i',here/q.name/'source.patch'],cwd=q/'joined',check=True)
 env=dict(os.environ,PROOF_SDK=str(sdk))
 def run(q):
  sp.run([sys.executable,here/'transfer.py',d,lower,q.name],env=env,check=True)
  assert read(q/'bindings.json.gz')==read(here/q.name/'bindings.json.gz')
 with ThreadPoolExecutor(max_workers=2) as pool:list(pool.map(run,[p,c]))
 extra=p/'joined/CacheDefault.lean';extra.write_bytes((p/'previous/CacheDefault.lean').read_bytes())
 checkenv=dict(os.environ,LEAN_PATH=str(p/'joined'),PATH=str(sdk)+':'+os.environ['PATH'])
 sp.run([sdk/'lean','-DwarningAsError=true','-o','CacheDefault.olean','CacheDefault.lean'],cwd=p/'joined',env=checkenv,check=True)
 sp.run([sdk/'leanchecker','CacheDefault'],cwd=p/'joined',env=checkenv,check=True)
 sp.run([sys.executable,here/'focus.py',r,d,sdk],check=True)
