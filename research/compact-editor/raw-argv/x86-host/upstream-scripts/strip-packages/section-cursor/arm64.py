from pathlib import Path
import struct,gzip,bz2,subprocess as sp,sys,hashlib
d=Path.cwd();e=Path(sys.argv[1]).resolve(); wt=['$ORIGIN/lib']
while len(':'.join(wt))<8192:wt.append(f'$ORIGIN/../plugins/plugin-{len(wt)-1:04d}/lib')
w=':'.join(wt);payload=b'common package data\n'*8192
for n,src in [('gzip',Path('/usr/bin/gzip')),('bzip2',Path('/usr/bin/bzip2')),('independent',d/'independent')]:
 folder=d/'arm'/n;folder.mkdir(parents=True,exist_ok=True);(folder/'lib').mkdir(exist_ok=True)
 p=folder/'lib'/('libbz2.so.1.0' if n=='bzip2' else 'libc.so.6');p.unlink(missing_ok=True);p.symlink_to(Path('/usr/lib/aarch64-linux-gnu')/p.name)
 out=folder/'out';sp.run([e,'--set-rpath',w,'--output',out,src],check=True)
 printed=folder/'with-print'
 for query in ['--print-rpath','--print-interpreter']:
  assert sp.check_output([e,query,'--set-rpath',w,'--output',printed,src])==sp.check_output([e,query,src])
  assert out.read_bytes()==printed.read_bytes()
 for t in ['strip','objcopy']:
  args=[t,'-o',folder/t,out] if t=='strip' else [t,out,folder/t];sp.run(args,check=True)
 for f in (out,folder/'strip',folder/'objcopy'):
  b=f.read_bytes();ph=struct.unpack_from('<Q',b,32)[0];rows=[struct.unpack_from('<II6Q',b,ph+i*56) for i in range(struct.unpack_from('<H',b,56)[0])];rs=[r for r in rows if r[0]==1]
  assert rs[-1][3]//4096 >= (rs[-2][3]+rs[-2][6]+4095)//4096
  assert sp.check_output([e,'--print-rpath',f])==w.encode()+b'\n'
  selected=sp.check_output(['/lib/ld-linux-aarch64.so.1','--list',f]);assert str(p).encode() in selected
  res=sp.check_output([f]+(['-n','-c'] if n=='gzip' else ['-c'] if n=='bzip2' else []),input=payload)
  if n=='independent':assert res==b'value=0 tail=17\n'
  else:assert (gzip.decompress if n=='gzip' else bz2.decompress)(res)==payload
  print(n,f.name,len(b),ph,rs[-1][3],hashlib.sha256(b).hexdigest())
 p.unlink()
 for f in (out,folder/'strip',folder/'objcopy'):
  assert str(p).encode() not in sp.check_output(['/lib/ld-linux-aarch64.so.1','--list',f])
  restored=sp.check_output([f]+(['-n','-c'] if n=='gzip' else ['-c'] if n=='bzip2' else []),input=payload)
  assert restored==res
