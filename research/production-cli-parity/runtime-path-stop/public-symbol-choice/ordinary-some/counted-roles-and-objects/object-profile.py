"""Keep ELF symbol and LOAD byte-identical while varying the owner's SHF_WRITE declaration."""
from pathlib import Path
import json,struct,subprocess,sys,hashlib
editor,src,app,operand,out=map(Path,sys.argv[1:]);out.mkdir()
b=src.read_bytes();sh,=struct.unpack_from('<Q',b,40);sw,sn=struct.unpack_from('<HH',b,58)
s=[struct.unpack_from('<II4QII2Q',b,sh+i*sw) for i in range(sn)]
pool=next(r[6] for r in s if r[1]==6);h=sh+pool*sw
rows=[]
for writable in [False,True]:
 original=out/('rw.so' if writable else 'ro.so');a=bytearray(b); base=s[pool][2];struct.pack_into('<Q',a,h+8,(base|1) if writable else (base&~1));original.write_bytes(a)
 for force in [False,True]:
  dst=out/f'out-{writable}-{force}.so';dst.write_bytes(b'SENTINEL')
  cmd=subprocess.run([editor,*(['--force-rpath'] if force else []),'--set-rpath','@'+str(operand),'--output',dst,original],capture_output=True)
  get=lambda f:subprocess.check_output([app,f]).decode().strip()
  rows.append(dict(writable=writable,force=force,status=cmd.returncode,error=cmd.stderr.decode(),original=get(original),emitted=get(dst) if cmd.returncode==0 else None,flags=int.from_bytes(a[h+8:h+16],'little'),source=hashlib.sha256(a).hexdigest(),sha=hashlib.sha256(dst.read_bytes()).hexdigest()))
(out/'receipt.json').write_text(json.dumps(rows,indent=2)+'\n')
print([(r['writable'],r['force'],r['original'],r['emitted']) for r in rows])
