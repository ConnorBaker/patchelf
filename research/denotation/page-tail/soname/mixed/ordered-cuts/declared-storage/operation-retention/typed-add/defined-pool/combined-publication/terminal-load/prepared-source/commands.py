from pathlib import Path
import json,sys,os,hashlib,subprocess as sp
T,sdk=map(Path,sys.argv[1:3]);group=sys.argv[3]
sha=lambda b:hashlib.sha256(b).hexdigest()
r={}
for source in sys.argv[4:]:
 for force in [False,True]:
  src=Path(source);src=src if src.is_absolute() else T/src
  out=T/'ordinary'/group/f'{src.name}-{force}';out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(b'SENTINEL')
  p=sp.run([sdk/'lean','--run',T/'MainOnly.lean','--set-rpath','/x',*(['--force-rpath'] if force else []),'--output',out,src],env=os.environ|{'LEAN_PATH':str(T/group)},capture_output=True)
  data=out.read_bytes();r[src.name+'-'+str(force)]=[p.returncode,p.stdout.decode(),p.stderr.decode(),len(data),sha(data)];print(src.name,force,p.returncode,len(data),p.stderr.decode()[:80],flush=True)
f=T/f'{group}-effects.json'
prior=json.loads(f.read_text()) if f.exists() else {}
f.write_text(json.dumps(prior|r,indent=1))
