import os,sys,subprocess,hashlib,json
from pathlib import Path
a=Path(__file__).resolve().parent; pure=Path(sys.argv[1]).resolve();exe=Path(sys.argv[2]); sdk=Path(sys.argv[3]);sources=[(Path(x),bytes.fromhex(old),bytes.fromhex(new)) for x,old,new in zip(sys.argv[4::3],sys.argv[5::3],sys.argv[6::3])]
sha=lambda b:hashlib.sha256(b).hexdigest()
out=[]
for i,(src,old,new) in enumerate(sources):
 d=pure/str(i);d.mkdir(parents=True);raw=src.read_bytes();(d/'input.elf').write_bytes(raw);(d/'old').write_bytes(old);(d/'new').write_bytes(new)
 env=dict(os.environ,NEEDED_INPUT=str(d/'input.elf'),NEEDED_OLD=str(d/'old'),NEEDED_NEW=str(d/'new'),NEEDED_OUTPUT=str(d/'witness'))
 cp=subprocess.run([sdk,'-DwarningAsError=true',a/'ForeignRun.lean'],cwd=a,env=env,capture_output=True);assert cp.returncode==0,(cp.stdout,cp.stderr)
 pc=subprocess.run([exe,'--replace-needed',old,new,'--output',d/'actual',d/'input.elf'],capture_output=True);assert pc.returncode==0,pc.stderr
 w=(d/'witness').read_bytes();assert w==(d/'actual').read_bytes()
 out.append(dict(source=sha(raw),old=old.hex(),new=new.hex(),produced=sha(w),changes=[j for j,(x,y) in enumerate(zip(raw,w)) if x!=y]))
print(json.dumps(out,indent=2))
