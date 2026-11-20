import argparse,json,statistics,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('exe',type=Path);p.add_argument('source',type=Path);a=p.parse_args()
results={}
modes=['old','staged','fused']
for profile,runs in [('package',18000),('sparse',1200),('dense',160),('failed-first',2000)]:
 vals={m:[] for m in modes};sums=set()
 for rep in range(6):
  order=modes[rep%3:]+modes[:rep%3]
  if rep%2: order=order[::-1]
  for mode in order:
   raw=subprocess.check_output([a.exe,a.source,mode,profile,str(runs)],text=True)
   t,s=map(int,raw.split());vals[mode].append(t);sums.add(s)
 assert len(sums)==1
 results[profile]={'runs':runs,'checksum':sums.pop(),'nanoseconds':vals,'medians':{m:statistics.median(v) for m,v in vals.items()}}
 print(json.dumps({profile:results[profile]}),flush=True)
