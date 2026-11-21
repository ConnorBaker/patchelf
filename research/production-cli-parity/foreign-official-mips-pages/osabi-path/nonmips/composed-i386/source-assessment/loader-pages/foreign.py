import hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
repo,sdk,old,new=map(Path,sys.argv[1:])
with tempfile.TemporaryDirectory() as t:
 w=Path(t);(w/'Driver.lean').write_text('import Patchelf.Main\n'); rows={}
 for arch in ['armhf','s390']:
  f=w/arch;f.write_bytes(subprocess.check_output(['git','-C',repo,'show',f'2b4b49d3:tests/no-rpath-prebuild/no-rpath-{arch}']))
  for pg in ['4096','8192']:
   r=[]
   for lib in [old,new]:
    dst=w/'target';dst.write_bytes(b'sentinel')
    p=subprocess.run([sdk/'bin/lean','--run','Driver.lean','--page-size',pg,'--set-rpath','$ORIGIN/libs','--output',dst,f],cwd=w,env=dict(os.environ,LEAN_PATH=str(lib)),capture_output=True)
    r.append([p.returncode,p.stderr.decode().strip(),hashlib.sha256(dst.read_bytes()).hexdigest()]);assert p.returncode==0 or dst.read_bytes()==b'sentinel'
   assert r[0]==r[1]; rows[arch+'-'+pg]=r[0]
 print(json.dumps(rows,indent=2))
