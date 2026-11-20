import hashlib,json,struct,subprocess
from pathlib import Path
D=Path(__file__).parent;src=D.parent/'case61/opaque.so';b=src.read_bytes();ph=struct.unpack_from('<Q',b,32)[0];size,n=struct.unpack_from('<HH',b,54)
row=next(ph+j*size for j in range(n)if struct.unpack_from('<I',b,ph+j*size)[0]==2);pos=struct.unpack_from('<Q',b,row+8)[0];stop=next(o+16 for o in range(0,1933,16)if struct.unpack_from('<Q',b,pos+o)[0]==0);result=[]
for tail in (-1,0,1,15,16):
 raw=bytearray(b);struct.pack_into('<QQ',raw,row+32,stop+tail,stop+tail);q=D/'mixed'/('extent'+str(tail)+'.so');q.write_bytes(raw)
 for name,exe in [('d9',D/'frozen'),('upstream',D/'suite/reference')]:
  a=subprocess.run([exe,'--print-rpath',q],capture_output=True);result.append({'endMinusFirstCompleteNull':tail,'size':stop+tail,'sha':hashlib.sha256(raw).hexdigest(),'editor':name,'rc':a.returncode,'stdout':a.stdout.decode(),'stderr':a.stderr.decode()})
(D/'mixed/extent.json').write_text(json.dumps(result,indent=2));print([(r['endMinusFirstCompleteNull'],r['editor'],r['rc'],r['stdout'].strip()) for r in result])
