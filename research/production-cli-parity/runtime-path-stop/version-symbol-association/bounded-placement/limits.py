import struct,json,sys,subprocess
from pathlib import Path
editor,src,d=map(Path,sys.argv[1:]);data=src.read_bytes();ph=struct.unpack_from('<Q',data,32)[0];width,n=struct.unpack_from('<HH',data,54)
p=next(ph+i*width for i in range(n) if struct.unpack_from('<I',data,ph+i*width)[0]==2)
off=struct.unpack_from('<Q',data,p+8)[0]
stop=next(j+16 for j in range(0,336,16) if struct.unpack_from('<Q',data,off+j)[0]==0)
r=[]
def guest(f):
 cmd="import ctypes as c,sys;d=c.CDLL(sys.argv[1]); print(d.answer(),c.c_uint64.in_dll(d,'second_need').value)"
 a=subprocess.run([sys.executable,'-c',cmd,f],capture_output=True,text=True)
 return [a.returncode,a.stdout.strip(),a.stderr]
for extra in [9,10,11,12,13,14,15,16,20,336-stop]:
 b=bytearray(data)
 struct.pack_into('<Q',b,p+32,stop+extra)
 inp=d/f'in-{extra}.so';out=d/f'out-{extra}.so';inp.write_bytes(b);out.write_bytes(b'SENTINEL')
 orig=guest(inp);q=subprocess.run([editor,'--set-rpath','$ORIGIN/new','--output',out,inp],capture_output=True,text=True)
 r.append(dict(extra=extra,source=orig,status=q.returncode,error=q.stderr,unchanged=out.read_bytes()==b'SENTINEL',guest=guest(out) if q.returncode==0 else None))
(d/'results.json').write_text(json.dumps(r,indent=2)+'\n')
for x in r: print(x['extra'],x['source'][:2],x['status'],x['guest'])
