"""Observe candidate eligibility, prefix exclusion and non-ENOENT errors through the CLI."""
import argparse,hashlib,json,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for n in ('world','editor','directory','out'):p.add_argument(n,type=Path)
a=p.parse_args()
root=a.directory; spelling=str(root).encode('ascii')
assert root.is_absolute() and len(spelling)==9
w=a.out; w.mkdir(exist_ok=False); root.mkdir(mode=0o700)
cases={}
try:
 base=bytearray((a.world/'aa').read_bytes())
 for off in (0x1015,0x5015):base[off:off+9]=spelling
 src=w/'source'; src.write_bytes(base)
 lib=root/'libsecond.so'
 for typ,extra in [('malformed',[]),('filtered',['--allowed-rpath-prefixes','/no']),('foreign',[]),('symlink-loop',[])]:
  if typ=='malformed':lib.write_bytes(b'short')
  if typ=='foreign':
   b=bytearray((a.world/'a/libsecond.so').read_bytes()); struct.pack_into('<H',b,18,183); lib.write_bytes(b)
  if typ=='symlink-loop':lib.unlink();lib.symlink_to(lib.name)
  dst=w/typ; dst.write_bytes(b'sentinel')
  op=subprocess.run([a.editor,'--shrink-rpath',*extra,'--output',dst,src],capture_output=True)
  out=dst.read_bytes()
  if typ in ('malformed','symlink-loop'):assert op.returncode and out==b'sentinel',(typ,op.stderr)
  else:
   assert op.returncode==0,(typ,op.stderr)
   for cell,pool in ((0x3f60,0x1000),(0x6f60,0x5000)):
    assert out[pool+struct.unpack_from('<I',out,cell)[0]]==0
  cases[typ]=dict(rc=op.returncode,error=op.stderr.decode().strip(),output=hashlib.sha256(out).hexdigest())
 assert src.read_bytes()==base
finally:
 lib.unlink(missing_ok=True);root.rmdir()
print(json.dumps(cases,indent=2))
