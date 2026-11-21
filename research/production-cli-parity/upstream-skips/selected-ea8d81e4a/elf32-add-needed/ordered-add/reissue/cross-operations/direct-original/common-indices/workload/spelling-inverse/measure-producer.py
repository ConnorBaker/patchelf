import sys
from pathlib import Path
import os,subprocess,json
d=Path(os.environ['D'])
k=Path(os.environ['K'])
obs=[]
for src,arg,count in [('many-256','libfoo.so',10),('unique','bar.so',20),('witnessed.split','libfoo.so',500)]:
 for tier in (['lower','image','image','lower'] if '--image' in sys.argv else ['lower','compact','compactHash','compactHash','compact','lower']):
    out=subprocess.check_output([k/'lean','--run',d/'Producer.lean',d/src,arg,str(count)],text=True,env=dict(os.environ,LEAN_PATH=str(d/tier)))
    n,_,elapsed,_,ticks,_=out.split()
    r=dict(source=src,requests=count,tier=tier,offers=int(n),elapsed_us=int(elapsed),cpu_ticks=int(ticks),hz=os.sysconf('SC_CLK_TCK'))
    obs.append(r)
    print(r,flush=True)
(d/(('image-' if '--image' in sys.argv else '')+'producer-times.json')).write_text(json.dumps(obs,indent=2)+'\n')
