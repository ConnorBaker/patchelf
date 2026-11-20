from pathlib import Path
import argparse, subprocess, struct, hashlib, json
p=argparse.ArgumentParser()
for n in ('source','editor','out'): p.add_argument(n,type=Path)
a=p.parse_args(); a.out.mkdir(exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
raw=a.source.read_bytes()
srcbytes=bytearray(raw)
assert srcbytes[0x5015:0x501f]==b'$ORIGIN/a\0'
srcbytes[0x5015:0x501f]=b'/absent/a\0'
report={}
for positive in (False,True):
 b=bytearray(srcbytes)
 if positive:
  b[0x101f:0x1029]=b'$ORIGIN/a\0'
  b[0x501f]=0
 src=a.out/('source-'+str(positive)); src.write_bytes(b)
 dst=a.out/('output-'+str(positive)); dst.write_bytes(b'sentinel')
 e=subprocess.run([a.editor,'--shrink-rpath','--output',dst,src],capture_output=True)
 out=dst.read_bytes()
 report[str(positive)]={'source':sha(b),'status':e.returncode,'error':e.stderr.decode().strip(),'output':sha(out)}
 if positive:
  assert e.returncode==0 and struct.unpack_from('<I',out,0x3f60)[0]==31,report
  assert [k for k,(x,y) in enumerate(zip(b,out)) if x!=y]==[0x3f60],report
 else: assert e.returncode!=0 and out==b'sentinel',report
 assert src.read_bytes()==b
print(json.dumps(report,indent=2))
