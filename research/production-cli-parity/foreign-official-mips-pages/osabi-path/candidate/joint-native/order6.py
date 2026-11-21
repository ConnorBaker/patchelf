import sys,runpy,tempfile,json,hashlib,gzip,subprocess
from pathlib import Path
d,q=map(Path,sys.argv[1:]);m=runpy.run_path(str(q/'flag-order.py')); h=m['sha']; old=json.loads((q/'flag-order.json').read_bytes()); r={}
b=bytearray(gzip.decompress(subprocess.check_output(['git','-C',q,'show','471decca:'+m['SOURCE']])))
b[772:780]=bytes.fromhex('01000000cd000000')
with tempfile.TemporaryDirectory() as t:
 w=Path(t); (w/'source').write_bytes(b);(w/'binary').write_bytes(b'\xff')
 for k,argv in m['CASES'].items():
  r[k]={}
  for who,binary in [('3919',d/'previous'),('d9e9',d/'candidate'),('upstream',d/'reference')]:
   dst=w/'out';dst.write_bytes(b'sentinel')
   p=subprocess.run([binary,*argv,'--output','out','source'],cwd=w,capture_output=True);data=dst.read_bytes()
   row=dict(status=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),output=h(data))
   if p.returncode:assert data==b'sentinel'
   else:
    row['abi']=data[7];row['printedPath']=subprocess.check_output([binary,'--print-rpath','out'],cwd=w).decode()
   r[k][who]=row
   if who!='d9e9':assert row==old['cases'][k][who],(k,who,row,old['cases'][k][who])
(d/'flag-orders.json').write_text(json.dumps(r,indent=2)+'\n')
