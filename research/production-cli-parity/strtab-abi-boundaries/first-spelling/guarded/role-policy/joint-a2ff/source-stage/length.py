from pathlib import Path
import subprocess, sys, json
root,binary=Path(sys.argv[1]),sys.argv[2]
dst=root/'length.out'; results=[]
for source in ('section/absent','section/present','flags/plain'):
 for n in (1,8,16,64,512,4095,4096,4097,65535):
  p='x'*n; dst.write_bytes(b'sentinel')
  r=subprocess.run([binary,'--set-rpath',p,'--output',dst,root/source],capture_output=True)
  out=subprocess.run([binary,'--print-rpath',dst],capture_output=True) if not r.returncode else None
  results.append(dict(source=source,n=n,rc=r.returncode,why=r.stderr.decode(errors='replace'),retained=dst.read_bytes()==b'sentinel',readback=out.stdout==p.encode()+b'\n' if out else None))
(root/'length.json').write_text(json.dumps(results,indent=2))
for rec in results:print(rec)
