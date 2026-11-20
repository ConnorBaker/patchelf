"""Controlled x86-64 PIE realization: extend first read-only segment by one pathname."""
import argparse,json,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('source','previous','output','qemu','sysroot','cwd'): p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
u=lambda b,o:struct.unpack_from('<Q',b,o)[0]
h=lambda b,o:struct.unpack_from('<H',b,o)[0]
ph=lambda b:[(at,struct.unpack_from('<IIQQQQQQ',b,at)) for at in range(u(b,32),u(b,32)+56*h(b,56),56)]
src=a.source.read_bytes(); chosen=a.previous.read_bytes();e=next(r for _,r in ph(chosen) if r[0]==3);wanted=chosen[e[2]:e[2]+e[5]]
shoff=u(src,40);oldinterp=next(r[2] for _,r in ph(src) if r[0]==3)
first=next(r for _,r in ph(src) if r[0]==1);cut=first[2]+first[5];pg=4096
assert first[1]==4 and first[2]==first[3]==0 and first[5]==first[6] and cut%pg+len(wanted)<=pg
assert all(r[0]!=1 or r==first or (r[3]//pg)*pg>=((cut+len(wanted)+pg-1)//pg)*pg for _,r in ph(src))
bs=bytearray(src[:cut]+wanted+bytes(pg-len(wanted))+src[cut:])
put=lambda pos,x:struct.pack_into('<Q',bs,pos,x)
put(40,shoff+pg)
for at,r in ph(src):
 if r[0]==3:
  for i,v in enumerate([cut,cut,cut,len(wanted),len(wanted)]):put(at+8+i*8,v)
 elif r==first:put(at+32,cut+len(wanted));put(at+40,cut+len(wanted))
 elif r[2]>=cut:put(at+8,r[2]+pg)
 else:assert r[2]+r[5]<=cut
for i in range(h(src,60)):
 at=shoff+i*64;dest=at+pg;off=u(src,at+24)
 if off==oldinterp:put(dest+16,cut);put(dest+24,cut);put(dest+32,len(wanted))
 elif off>=cut:put(dest+24,off+pg)
 else:assert off+u(src,at+32)<=cut
a.output.write_bytes(bs);a.output.chmod(0o755)
r=subprocess.run([a.qemu,'-L',a.sysroot,a.output],cwd=a.cwd,capture_output=True)
print(json.dumps(dict(code=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex(),cut=cut,firstPageEnd=pg,pathname=wanted.hex(),size=len(bs),sourceSize=len(src))))
