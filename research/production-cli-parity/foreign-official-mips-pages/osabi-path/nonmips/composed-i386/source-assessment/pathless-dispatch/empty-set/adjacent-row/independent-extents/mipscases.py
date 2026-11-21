from pathlib import Path
import os,json,hashlib,subprocess
d=Path.cwd();w=Path(os.environ['LOWER']);s=Path(os.environ['SDK'])/'bin/lean'
res={}
for src in sorted((d/'mips').glob('*.so')):
 variants=[]
 for root in (w,d/'lean'):
  out=d/'mout';out.write_bytes(b'SENTINEL')
  run=subprocess.run([s,'--run','MainTrial.lean','--add-debug-tag','--output',out,src],capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(root)))
  variants.append([run.returncode,run.stderr.strip(),hashlib.sha256(out.read_bytes()).hexdigest()])
 assert variants[0]==variants[1],(src,variants)
 res[src.name]=variants[0]
print(json.dumps(res,indent=2,sort_keys=True))
