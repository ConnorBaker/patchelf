"""An ordinary declared object and a separately elected runtime NOTYPE alias into the same payload."""
from pathlib import Path
import subprocess,struct,json,sys,hashlib
base,nominal,operand,app,old,new,out=map(Path,sys.argv[1:]);out.mkdir()
b=bytearray(base.read_bytes()); sh=struct.unpack_from('<Q',b,40)[0];step,count=struct.unpack_from('<HH',b,58)
rows=[struct.unpack_from('<II4QII2Q',b,sh+i*step) for i in range(count)];d=next(r for r in rows if r[1]==6);pool=rows[d[6]];assert pool[4]==416
sym=next(r for r in rows if r[1]==11)
b[sym[4]+24:sym[4]+48]=nominal.read_bytes()[sym[4]+24:sym[4]+48]
assert b[504+24+4]&15==1
b[504+24+4] &= 0xf0
ph=struct.unpack_from('<Q',b,32)[0];struct.pack_into('<QQ',b,ph+32,0x351,0x351)
r=[]
for displaced in [False,True]:
 data=bytearray(b)
 if displaced:
  data[0x300:0x300+pool[5]]=data[pool[4]:pool[4]+pool[5]]
  struct.pack_into('<Q',data,sh+step*d[6]+24,0x300)
 src=out/f'source-{displaced}.so';src.write_bytes(data)
 for name,editor in [('old',old),('new',new)]:
  dst=out/f'{name}-{displaced}.so';dst.write_bytes(b'SENTINEL')
  cmd=subprocess.run([editor,'--set-rpath','@'+str(operand),'--output',dst,src],capture_output=True)
  g=lambda f:subprocess.check_output([app,f]).decode().strip()
  r.append(dict(displaced=displaced,editor=name,status=cmd.returncode,old=g(src),new=g(dst) if not cmd.returncode else None,error=cmd.stderr.decode(),source=hashlib.sha256(data).hexdigest()))
print(r);(out/'receipt.json').write_text(json.dumps(r,indent=2)+'\n')
