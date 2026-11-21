from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json,os,subprocess,sys,hashlib
d=Path.cwd();base,new,sdk=(Path(p).resolve() for p in sys.argv[1:4]);ffi=Path(sys.argv[4]).resolve() if len(sys.argv)>4 else None
driver=d/'Run.lean';driver.write_text('import Patchelf.Main\n')
def run(t):
 idx,(name,force,raw)=t
 p=d/f'arg{idx}';p.write_bytes(raw)
 result=[]
 for w in [base,new]:
  dest=d/f'out{idx}'
  dest.write_bytes(b'destination')
  cmd=[sdk/'lean',*(['--load-dynlib='+str(ffi)] if ffi else []),'--run',driver,*(['--force-rpath'] if force else []),'--set-rpath',('@'+str(p) if ffi else raw.decode()),'--output',dest,d/(name+'.so')]
  r=subprocess.run(cmd,env=dict(os.environ,LEAN_PATH=str(w)),capture_output=True)
  result.append((r.returncode,r.stderr.decode(),r.stdout.decode(),dest.read_bytes()))
  assert 'Could not find native implementation' not in r.stderr.decode()
  if r.returncode:assert dest.read_bytes()==b'destination'
 assert result[0]==result[1],(t,result[0][:3],result[1][:3])
 code,err,out,bs=result[0];assert not out
 return dict(file=name,force=force,raw=raw.hex(),code=code,error=err,sha256=hashlib.sha256(bs).hexdigest(),size=len(bs))
args=[(n,f,r) for n in ['libfixture','absent','unread-path','unread-needed','15-29','29-15'] for f in [False,True] for r in ([b'newpath',b'',b'\x00x',b'a\x00b'] if ffi else [b'newpath',b''])]
with ThreadPoolExecutor(4) as pool:rows=list(pool.map(run,enumerate(args)))
print(json.dumps(rows,sort_keys=True))
