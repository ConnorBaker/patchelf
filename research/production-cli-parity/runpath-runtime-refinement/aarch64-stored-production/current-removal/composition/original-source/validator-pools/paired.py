"""Check the linked section and validation paths after a successful stored set."""
import hashlib,json,struct,subprocess,sys
from pathlib import Path
from roles import observe
work,cli=Path(sys.argv[1]),sys.argv[2]
decoy=(work/'decoy1541/in').read_bytes()
assert hashlib.sha256(decoy).hexdigest()=='dcfc793f4638d33940258b2de02777bc231b33cb6befafa0e12dbeb09333f8ac'
sht=struct.unpack_from('<Q',decoy,40)[0]
shstr=struct.unpack_from('<Q',decoy,sht+64*27+24)[0]
out=work/'paired';out.mkdir(exist_ok=False); rows={}
for label in ('proper-fileonly','wrong-fileonly','present-identity-dupDYN','present-identity-overlap'):
 b=bytearray((work/'decoy1541/set').read_bytes() if 'identity' in label else decoy)
 if 'identity' in label:
  if 'dupDYN' in label:b[sht+64*25+4:sht+64*26]=b[sht+64*21+4:sht+64*22]
  else:struct.pack_into('<QQ',b,sht+64*25+24,65007,0)
 else:
  struct.pack_into('<I',b,64+56*4,0)
  if label=='proper-fileonly':
   for i,name in [(6,b'.dynstr\x00'),(26,b'.decoyX\x00')]:
    off=shstr+struct.unpack_from('<I',b,sht+64*i)[0];b[off:off+len(name)]=name
 src=out/(label+'.in');dest=out/(label+'.out');src.write_bytes(b);dest.write_bytes(b'sentinel')
 p=subprocess.run([cli,'--set-rpath','GLIBCXX_3.4.32','--output',dest,src],capture_output=True,timeout=30)
 ob=observe(dest.read_bytes()) if p.returncode==0 else {}
 rows[label]={'rc':p.returncode,'err':p.stderr.decode(),'unchanged':dest.read_bytes()==src.read_bytes(),'sentinel':dest.read_bytes()==b'sentinel','linked':[[x for t,x in z['linked'] if t==29] for z in ob.get('section',[])]}
 assert src.read_bytes()==b
print(json.dumps(rows,indent=2))
