import json, subprocess, sys
from pathlib import Path
ed,base,dst=map(Path,sys.argv[1:]);dst.mkdir()
for sub in ('old','new'):(dst/sub).symlink_to(base/sub)
def guest(p):
 r=subprocess.run([sys.executable,'-c',"import ctypes as c,sys; d=c.CDLL(sys.argv[1]); print(d.answer(),c.c_uint16.in_dll(d,'second_need').value)",str(p)],capture_output=True,text=True);return [r.returncode,r.stdout.strip(),r.stderr.strip()]
rows=[]
for shape in ['alias','adjacent','runtime-only']:
 src=base/(shape+'.so')
 for path in [False,True]:
  out=dst/(shape+str(path)+'.so');out.write_bytes(b'STOP')
  a=[ed,'--clear-symbol-version','api',*(['--set-rpath','$ORIGIN/new'] if path else []),'--output',out,src]
  r=subprocess.run(a,capture_output=True,text=True)
  row=[shape,path,guest(src),r.returncode,r.stderr.strip(),out.read_bytes()==b'STOP',guest(out) if not r.returncode else None]
  rows.append(row);print(row,flush=True)
(dst/'result.json').write_text(json.dumps(rows,indent=2))
