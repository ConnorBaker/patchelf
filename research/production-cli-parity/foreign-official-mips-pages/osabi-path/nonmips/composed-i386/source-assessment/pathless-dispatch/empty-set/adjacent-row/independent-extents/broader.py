"""Reach the real ordinary FE6e callers of the relaxed inserter with both sufficient and short extents."""
from pathlib import Path
import struct,subprocess,os,json,hashlib
w=lambda b,p: struct.unpack_from('<I',b,p)[0]
def put(b,p,x):struct.pack_into('<I',b,p,x)
alias=Path('guest/lib/ld-alt.so.2')
if not alias.is_symlink():alias.symlink_to('ld-linux.so.2')
r={}
for sizes in [(240,240,208),(208,240,200),(208,200,200)]:
 b=bytearray(Path('src.elf').read_bytes())
 ph,sh=struct.unpack_from('<II',b,28);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
 p,=[ph+i*ps for i in range(pn) if w(b,ph+i*ps)==2]
 s,=[sh+i*ss for i in range(sn) if w(b,sh+i*ss+4)==6]
 for pos,n in zip([p+16,p+20,s+20],sizes):put(b,pos,n)
 Path('other-src').write_bytes(b);Path('other-src').chmod(0o755)
 group={}
 for name,extra in [('standalone',[]),('interp',['--set-interpreter','/lib/ld-alt.so.2']),('keep',['--no-clobber-old-sections']),('both',['--set-interpreter','/lib/ld-alt.so.2','--no-clobber-old-sections'])]:
  group[name]={}
  for prod,tool in [('old',[os.environ['PRIOR']]),('candidate',['lean','--run','MainTrial.lean'])]:
   out=Path('other-out');out.write_bytes(b'sentinel');out.chmod(0o755)
   a=subprocess.run(tool+extra+['--set-rpath','$ORIGIN/libs','--output',str(out),'other-src'],capture_output=True,text=True)
   data=out.read_bytes();obs={'status':a.returncode,'stderr':a.stderr.strip(),'sha':hashlib.sha256(data).hexdigest()}
   if not a.returncode:
    ph,sh=struct.unpack_from('<II',data,28);ps,pn,ss,sn=struct.unpack_from('<4H',data,42);progs=[ph+i*ps for i in range(pn)];dp,=[p for p in progs if w(data,p)==2];ip,=[p for p in progs if w(data,p)==3];ds,=[sh+i*ss for i in range(sn) if w(data,sh+i*ss+4)==6]
    obs['sizes']=[w(data,dp+16),w(data,dp+20),w(data,ds+20)]
    start=w(data,ip+4);obs['interp']=data[start:data.index(0,start)].decode()
    pr=subprocess.run(['lean','--run','Probe.lean','other-src','other-out','29'],capture_output=True,text=True);obs['reads']=pr.stdout.strip()
    g=subprocess.run([os.environ['QEMU'],'-L',str(Path('guest').resolve()),str(out.resolve())],capture_output=True,text=True);obs['guest']=[g.returncode,g.stdout.strip()]
   group[name][prod]=obs
 r[str(sizes)]=group
print(json.dumps(r,sort_keys=True,indent=2))
