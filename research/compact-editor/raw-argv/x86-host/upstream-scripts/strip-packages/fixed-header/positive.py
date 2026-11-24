from pathlib import Path
import bz2, gzip, subprocess as sp, struct, hashlib, json, os, shutil, sys
d=Path(sys.argv[1]).resolve(); exe=Path(sys.argv[2]).resolve()
def digest(b):return hashlib.sha256(b).hexdigest()
def run(*args, **kw):return sp.check_output(list(args),**kw)
def structure(path):
 b=path.read_bytes()
 ph,sh=struct.unpack_from('<QQ',b,32);ps,pn,ss,sn,ns=struct.unpack_from('<HHHHH',b,54)
 progs=[struct.unpack_from('<II6Q',b,ph+i*ps) for i in range(pn)]
 rows=[struct.unpack_from('<II4QII2Q',b,sh+i*ss) for i in range(sn)]
 strings=rows[ns][4];sections={b[strings+x[0]:b.index(0,strings+x[0])].decode():x[1:] for x in rows}
 dyn=sections['.dynstr']
 return b,ph,progs,sections,{'size':len(b),'sha256':digest(b),'e_phoff':ph,'e_phnum':pn,'first_load_end':min(r[2]+r[5] for r in progs if r[0]==1),'dynstr_va_pos_len':dyn[2:5]}
path=(d/'path').read_text()
answer={}
for source,codec,libname in [('/usr/bin/gzip',gzip,'libc.so.6'),('/usr/bin/bzip2',bz2,'libbz2.so.1.0')]:
 src=Path(source); root=d/(src.name+'-test');root.mkdir(exist_ok=True)
 lib=root/'lib';lib.mkdir(exist_ok=True);lp=lib/libname
 lp.unlink(missing_ok=True); lp.symlink_to(Path('/usr/lib/aarch64-linux-gnu')/libname)
 original=root/'old';shutil.copy2(src,original)
 issued=root/'issued'; stripped=root/'stripped';copied=root/'copied'
 run(exe,'--set-rpath',path,'--output',issued,original)
 printed=root/'with-print'
 assert run(exe,'--print-interpreter','--set-rpath',path,'--output',printed,original)==run(exe,'--print-interpreter',original)
 assert printed.read_bytes()==issued.read_bytes()
 ob,oph,ops,oss,og=structure(original);ib,iph,ips,iss,ig=structure(issued)
 assert oph==iph and ops!=ips and len(ops)==len(ips)
 for p,q in zip(ops,ips):
  if p!=q:assert p[:5]==q[:5] and p[0]==1 and p[5]==p[6]<q[5]==q[6] and p[7]==q[7]
 assert len(ob)==len(ib) and ob[:64]==ib[:64]
 run('strip','-o',stripped,issued);run('objcopy',issued,copied)
 payload=b'common package data\n'*8192; outcomes={};streams=set()
 for file in (original,issued,stripped,copied):
  b,ph,ps,ss,g=structure(file)
  if file!=original:
   assert (ph,ps)==(iph,ips)
   assert ss['.dynstr'][2:5]==iss['.dynstr'][2:5]
   assert run(exe,'--print-rpath',file)==path.encode()+b'\n'
  args=['-n','-c'] if codec==gzip else ['-c']
  out=run(file,*args,input=payload);assert codec.decompress(out)==payload
  took=str(lp).encode() in run('/lib/ld-linux-aarch64.so.1','--list',file)
  assert took==(file!=original)
  streams.add(digest(out)); outcomes[file.name]=dict(**g,private_lib=took,compressed=digest(out))
 def membership(f):
  return run('readelf','-Wl',f).split(b'Section to Segment mapping:')[1]
 assert all(membership(f)==membership(original) for f in [issued,stripped,copied])
 assert len(streams)==1
 lp.unlink()
 for file in (issued,stripped,copied):
  assert str(lp).encode() not in run('/lib/ld-linux-aarch64.so.1','--list',file)
  assert digest(run(file,*args,input=payload)) in streams
 answer[src.name]=outcomes
print(json.dumps(answer,indent=2))
