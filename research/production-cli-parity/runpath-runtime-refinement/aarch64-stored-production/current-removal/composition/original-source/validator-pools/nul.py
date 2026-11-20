"""Intervene at the requested spelling's final byte in both numeric pool views."""
import hashlib,json,struct,subprocess,sys
from pathlib import Path
from roles import observe
w=Path(sys.argv[1]); cli=sys.argv[2]; d=w/'matched-nul';d.mkdir(exist_ok=False)
rows={};T='GLIBCXX_3.4.32'
for span in (1554,1555):
 b=bytearray((w/'decoy1541/in').read_bytes());sht=struct.unpack_from('<Q',b,40)[0]
 struct.pack_into('<Q',b,sht+6*64+32,span)
 i=next(i for i in range(64480,64976,16) if struct.unpack_from('<Q',b,i)[0]==10);struct.pack_into('<Q',b,i+8,span)
 s=d/str(span);s.write_bytes(b);s.chmod(0o755);dst=s.with_suffix('.out');dst.write_bytes(b'sentinel')
 def run(args):p=subprocess.run(args,capture_output=True,timeout=30);return [p.returncode,p.stdout.decode(errors='replace').strip(),p.stderr.decode(errors='replace').strip()]
 r=rows[span]={'source':hashlib.sha256(b).hexdigest(),'oldNative':run([s,'--version']),'set':run([cli,'--set-rpath',T,'--output',dst,s])}
 if r['set'][0]==0:
  dst.chmod(0o755);r['newNative']=run([dst,'--version']);p=observe(dst.read_bytes())['program'][0];r['runpath']=[None if x is None else bytes.fromhex(x).decode() for t,x in p['refs'] if t==29]
 else:assert dst.read_bytes()==b'sentinel'
 assert s.read_bytes()==b
print(json.dumps(rows,indent=2))
