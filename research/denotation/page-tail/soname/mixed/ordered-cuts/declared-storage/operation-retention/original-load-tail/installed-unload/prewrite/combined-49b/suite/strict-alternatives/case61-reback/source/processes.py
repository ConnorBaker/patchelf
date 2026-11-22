import gzip,hashlib,json,os,runpy,sys
from pathlib import Path
if __name__=='__main__':
 import resource,shutil,subprocess as sp,tempfile
 t=Path(sys.argv[1]);q=Path(__file__).resolve().parent.parent
 script=q.parents[5]/'native-frame.py'
 code='import runpy,sys; from pathlib import Path;'+f'n=runpy.run_path({str(script)!r});'+'sys.stdout.buffer.write(n[sys.argv[1]](Path(sys.argv[2]),130960,1821))'
 def run(md,f):
  r=sp.run([sys.executable,'-IB','-c',code,md,f],capture_output=True,timeout=20)
  return (r.returncode,len(r.stdout),hashlib.sha256(r.stdout).hexdigest() if not r.returncode else None,r.stderr.decode(errors="replace").splitlines()[-1:] if r.returncode else [],r.stdout)
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
 with tempfile.TemporaryDirectory(prefix='patchelf-fresh-backing-') as d:
  w=Path(d); result={}
  for name in ['none','moved','pageAlias','equalAlias','duplicate-spelling']:
   pair=[w/'input',w/'output']
   for f,n in zip(pair,[name,name+'.proposal']):shutil.copyfile(t/n,f);f.chmod(0o755)
   result[name]={}
   for md in ['linux','glibc']:
    a,b=[run(md,f) for f in pair]; result[name][md]=dict(original=a[:4],output=b[:4],changed=sum(x!=y for x,y in zip(a[-1],b[-1])) if not a[0] and not b[0] else None)
  print(json.dumps(result,indent=2))
