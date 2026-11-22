from paired import *
import statistics
rng={}
for nm in ('common','cut96-6','cut184-6','cut200-6','cut208-6'):
 f=d/'final-cases'/nm;groups={'8d616':[],'current':[]}
 for i in range(12):
  for tag,editor in list([('8d616',d/'previous'),('current',ed)])[::1 if i%2 else -1]:
   dest=d/'timed-out';dest.write_bytes(b'sentinel');start=time.monotonic_ns()
   p=sp.run([editor,'--add-rpath','x','--output',dest,f],capture_output=True,timeout=15);ms=(time.monotonic_ns()-start)/1e6
   groups[tag].append([round(ms,3),p.returncode,suite.digest(dest)])
 rng[nm]={'runs':groups,'medianMilliseconds':{k:statistics.median(a[0]for a in v) for k,v in groups.items()}}
put('timings.json.gz',rng)
