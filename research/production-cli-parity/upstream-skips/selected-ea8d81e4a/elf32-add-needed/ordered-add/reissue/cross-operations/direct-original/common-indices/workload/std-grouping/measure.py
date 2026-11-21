import hashlib,json,os,re,subprocess
from pathlib import Path
d=Path(os.environ['D'])
k=Path(os.environ['K'])
tests=[('witnessed.split','witnessed.split.suffix-joint',10),('many-32','want.32',4),('many-128','want.128',4),('many-256','want.256',4)]
obs=[]
for s,t,n in tests:
    target=(d/t).read_bytes()
    for tier in ['lower','experiment','fast','fast','experiment','lower']:
        result=subprocess.run([k/'lean','--run',d/'Whole.lean',d/s,d/'out',str(n)],check=True,text=True,capture_output=True,env={**os.environ,'LEAN_PATH':str(d/tier)})
        assert not result.stderr and (d/'out').read_bytes()==target,(s,tier)
        elapsed,cpu=map(int,re.fullmatch(r'\d+ calls (\d+) us (\d+) ticks\n',result.stdout).groups())
        obs.append(dict(input=s,tier=tier,calls=n,elapsed_us=elapsed,cpu_ticks=cpu,ticks_per_sec=os.sysconf('SC_CLK_TCK'),sha256=hashlib.sha256(target).hexdigest()))
        print(json.dumps(obs[-1]),flush=True)
(d/'timing.json').write_text(json.dumps(obs,indent=2)+'\n')
