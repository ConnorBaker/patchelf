from pathlib import Path
import sys,hashlib,time,subprocess,json,re
def run(w,editor,base):
 w=Path(w).resolve();b=Path(base).read_bytes()
 h=lambda buf:hashlib.sha256(buf).hexdigest()
 out=[]
 for extra in [0,2048,16384,131072,1048576]:
  src=w/f'i{extra}'; dst=w/f'o{extra}';s=b+bytes(extra);src.write_bytes(s);src.chmod(0o755);dst.write_bytes(b'sentinel');dst.chmod(0o755)
  guest=lambda f:subprocess.run([str(f)],capture_output=True,timeout=2).returncode
  dl=lambda f:subprocess.check_output([sys.executable,'-IS','-c','import ctypes,sys;print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),"sampled").value)',str(f)],timeout=2,text=True).strip()
  before=[guest(src),dl(src)]
  assert before==[53,'0']
  t=time.monotonic()
  try:
   x=subprocess.run([editor,'--force-rpath','--set-rpath','$ORIGIN/../lib/long-directory-name','--output',dst,src],capture_output=True,timeout=3)
   status=x.returncode;diag=x.stderr.decode()
  except subprocess.TimeoutExpired:status='timeout';diag=''
  elapsed=time.monotonic()-t
  after=[guest(dst),dl(dst)] if status==0 else None
  row=dict(added=extra,elapsed=round(elapsed,5),status=status,before=before,after=after,source=h(s),out=h(dst.read_bytes()),diagnostic=diag)
  if status == 0:
   tags=re.findall(r'\((RPATH|RUNPATH)\).*?\[(.*?)\]',subprocess.check_output(['readelf','-Wd',dst],text=True,timeout=2))
   assert tags==[('RPATH','$ORIGIN/../lib/long-directory-name')]
   row['path']=[list(r) for r in tags]
  assert src.read_bytes()==s
  out.append(row);print(row,flush=True)
 (w/'profile.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(*sys.argv[1:])
