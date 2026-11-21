import hashlib,json,os,subprocess as sp,sys
from pathlib import Path
sdk,up,lo,d=map(Path,sys.argv[1:])
env=os.environ|{'LEAN_PATH':str(up)+':'+str(lo)}
rec={}
for x in ('27','28','29','30','absent'):
 dest=d/(x+'.wire');dest.write_bytes(b'unpublished')
 s=sp.run([sdk/'lean','--run',up/'WireRun.lean',d/x,'RIGIN',dest],env=env,text=True,capture_output=True)
 expected=(x=='30');assert (s.returncode==0)==expected,(x,s.stderr,s.stdout)
 assert dest.read_bytes()==((d/(x+'.out')).read_bytes() if expected else b'unpublished')
 rec[x]=[s.returncode,s.stderr.strip(),hashlib.sha256(dest.read_bytes()).hexdigest()]
print(json.dumps(rec,indent=2))
