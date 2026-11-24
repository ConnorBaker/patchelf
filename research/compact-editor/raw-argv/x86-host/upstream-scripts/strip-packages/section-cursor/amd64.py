from pathlib import Path
import os, subprocess as s, hashlib, gzip, struct,sys
d=Path.cwd();src=Path(os.environ.get('GZIP_SOURCE',d/'distro/usr/bin/gzip')).resolve();ed=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else d/'editor/.lake/build/bin/patchelf'
q=os.environ.get('QEMU_X86_64','/nix/store/0pdc1hrqm1hiyw25cxjas2mx10sinry8-qemu-for-vm-tests-11.1.2/bin/qemu-x86_64');guest=d/'guest'
run=lambda *args,**kw:s.check_output(args,**kw)
w=['$ORIGIN/lib']
while len(':'.join(w))<int(os.environ.get('REQUEST_BYTES','8192')):w.append(f'$ORIGIN/../plugins/plugin-{len(w)-1:04d}/lib')
w=':'.join(w)
env={**os.environ,'LD_LIBRARY_PATH':str(d/'cross/usr/lib/aarch64-linux-gnu')}
folder=d/'work';folder.mkdir(exist_ok=True);lib=folder/'lib';lib.mkdir(exist_ok=True);p=lib/'libc.so.6';p.unlink(missing_ok=True);p.symlink_to(guest/'usr/lib/x86_64-linux-gnu/libc.so.6')
opts=['--no-clobber-old-sections'] if os.environ.get('KEEP') else []
out=folder/'emitted';run(ed,*opts,'--set-rpath',w,'--output',out,src)
printed=folder/'with-print'; old_print=run(ed,'--print-interpreter',src)
assert run(ed,'--print-interpreter',*opts,'--set-rpath',w,'--output',printed,src)==old_print
assert printed.read_bytes()==out.read_bytes()
assert run(ed,'--print-rpath',*opts,'--set-rpath',w,'--output',printed,src)==run(ed,'--print-rpath',src)
assert printed.read_bytes()==out.read_bytes()
for tool in ['strip','objcopy']:
 op=d/f'cross/usr/bin/x86_64-linux-gnu-{tool}'
 run(op,*(['-o',folder/tool,out] if tool=='strip' else [out,folder/tool]),env=env)
def layout(p):
 b=p.read_bytes(); ph=struct.unpack_from('<Q',b,32)[0];n=struct.unpack_from('<H',b,56)[0]
 raw=[struct.unpack_from('<II6Q',b,ph+56*i) for i in range(n)]
 rows=[r for r in raw if r[0]==1];leases=[(r[2],r[3],r[5],r[6]) for r in rows]
 return b,ph,raw,leases
def sections(b):
 at=struct.unpack_from('<Q',b,40)[0]; n=struct.unpack_from('<H',b,60)[0]; idx=struct.unpack_from('<H',b,62)[0]
 ss=[struct.unpack_from('<II4QII2Q',b,at+64*i) for i in range(n)]
 names=ss[idx][4];return {b[names+s[0]:b.index(0,names+s[0])]:s for s in ss}
views=[]
if opts:
 srcbytes=src.read_bytes(); old=sections(srcbytes)[b'.dynstr']
 initial=srcbytes[old[4]:old[4]+old[5]];retired=os.environ.get('RETIRED','').encode()
 if retired:
  assert initial.count(retired+b'\0')==1
  initial=initial.replace(retired+b'\0',b'X'*len(retired)+b'\0')
 assert out.read_bytes()[old[4]:old[4]+old[5]]==initial
for f in (src,out,folder/'strip',folder/'objcopy'):
 b,ph,raw,rs=layout(f);print(f.name,len(b),ph,'last LOAD',rs[-1],'previous nominal end',rs[-2][1]+rs[-2][3],hashlib.sha256(b).hexdigest())
 if f!=src:
  assert rs[-1][1]//4096 >= (rs[-2][1]+rs[-2][3]+4095)//4096
  ss=sections(b); ds=ss[b'.dynstr']; table=next(r for r in raw if r[0]==6)
  assert table[2]==ph and table[5]==len(raw)*56
  def at(addr,n):
   ls=[fo+addr-va for fo,va,size,mem in rs if va<=addr and addr+n<=va+size]
   assert len(ls)==1
   return ls[0]
  assert at(table[3],len(raw)*56)==ph and at(ds[3],ds[5])==ds[4]
  dy=ss[b'.dynamic'];entries=dict(struct.iter_unpack('<QQ',b[dy[4]:dy[4]+dy[5]]))
  assert (entries[5],entries[10])==(ds[3],ds[5])
  views.append((table[3],ds[3],b[ds[4]:ds[4]+ds[5]]))
if os.environ.get('CHECK_CURSOR'):
 assert views[0]==views[1]==views[2]
payload=b'common package data\n'*8192
for mode in ['private','withdrawn']:
 if mode=='withdrawn':p.unlink()
 for f in (src,out,folder/'strip',folder/'objcopy'):
  look=run(q,'-L',guest,guest/'usr/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2','--list',f)
  stream=run(q,'-L',guest,f,'-n','-c',input=payload)
  assert gzip.decompress(stream)==payload and (str(p).encode() in look)==(mode=='private' and f!=src)
  if f!=src:assert run(ed,'--print-rpath',f)==w.encode()+b'\n'
  print(f.name,mode,hashlib.sha256(stream).hexdigest(),'private',str(p).encode() in look)
