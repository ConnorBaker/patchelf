from paired import *
import runpy
dup=runpy.run_path(str(cov/'product-suite/early-multiple-599b3eb9/duplicate.py'))
f=d/'dup';f.write_bytes(gzip.decompress((cov/'pool-one-write/native-69805713e/fixtures/dup.gz').read_bytes()));assert suite.digest(f)=='f7b5a27ac71336d5a7d9eb66802746803c60ae0face66acd9056adb7bf770ed4'
req=d/'op';req.write_bytes(b'$ORIGIN/.\0tail');res={}
for tag,argv in [('same',['--force-rpath','--set-rpath','$ORIGIN/.']),('changed',['--force-rpath','--set-rpath','ab']),('counted',['--set-rpath','@'+str(req)])]:
 res[tag]={}
 for nm,e in [('selected',selected),('e3ba',d/'e3ba'),('candidate',ed),('upstream',kit.REFERENCE)]:
  out=d/('dup-'+tag+'-'+nm);out.write_bytes(b'sentinel');t=out.stat().st_mtime_ns
  s=sp.run([e,*argv,'--output',out,f],capture_output=True);v={'rc':s.returncode,'stdout':s.stdout.decode(),'stderr':s.stderr.decode(),'sha':suite.digest(out)}
  if not s.returncode:v['observed']=dup['observe'](e,out)
  else: v['preserved']=out.read_bytes()==b'sentinel' and out.stat().st_mtime_ns==t
  res[tag][nm]=v
put('duplicate.json',res);print({t:{nm:(rec['rc'],rec['sha'][:9]) for nm,rec in vs.items()} for t,vs in res.items()})
