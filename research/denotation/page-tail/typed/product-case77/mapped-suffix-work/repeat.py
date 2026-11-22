import sys,time,statistics,random,json,subprocess
from pathlib import Path
w=Path(sys.argv[1])
rows=[]; names=[0,2048,16384,131072,1048576]
for rep in range(7):
 order=list(names);random.Random(1307+rep).shuffle(order)
 for n in order:
  f=w/f'i{n}'
  for op,flags in [('force',['--force-rpath','--set-rpath','$ORIGIN/../lib/long-directory-name','--output',w/'copy']),('print',['--print-rpath'])]:
   t=time.perf_counter();p=subprocess.run([sys.argv[2],*flags,f],capture_output=True,timeout=3);dt=time.perf_counter()-t
   assert p.returncode==0
   rows.append([rep,n,op,dt])
(w/'repeat.json').write_text(json.dumps(rows,indent=1))
for n in names:
 print(n,[round(statistics.median(t for _,k,a,t in rows if k==n and a==op)*1000,3) for op in ['force','print']])
