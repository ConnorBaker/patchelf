from pathlib import Path
import hashlib,json,os,shutil,struct,subprocess,sys
w=Path(sys.argv[1]);stage=w.parent
def sha(b):return hashlib.sha256(b).hexdigest()
def info(b):
 u=lambda p:struct.unpack_from('<I',b,p)[0];h=lambda p:struct.unpack_from('<H',b,p)[0]
 ph=[u(28)+i*h(42) for i in range(h(44))];sh=[u(32)+i*h(46) for i in range(h(48))]
 dh,= [x for x in sh if u(x+4)==6];dp,=[x for x in ph if u(x)==2]
 def table(off,n,addr):
  r=list(struct.iter_unpack('<II',b[off:off+n]));stop=next(i for i,p in enumerate(r) if p[0]==0)
  return dict(count=stop,rows=r[:stop],tail=r[stop:],rel=[(addr+8*i+v)%2**32 for i,(t,v) in enumerate(r[:stop]) if t==0x70000035])
 addr,sz=u(dp+8),u(dp+16);loc={u(x+4)+addr-u(x+8) for x in ph if u(x)==1 and u(x+8)<=addr and addr+sz<=u(x+8)+u(x+16)};assert len(loc)==1
 return dict(cells=[dp+16,dp+20,dh+20],extents=[u(dp+16),u(dp+20),u(dh+20)],nominal=table(u(dh+16),u(dh+20),u(dh+12)),runtime=table(loc.pop(),sz,addr),section=u(dh+16),addr=addr)
def limit(data):
 x=info(data);b=bytearray(data)
 for field in x['cells']:struct.pack_into('<I',b,field,8*(x['nominal']['count']+1))
 return bytes(b)
assert limit((w/'libfoo').read_bytes())==(w/'input/full').read_bytes()
t=limit((w/'relative').read_bytes());main=w/'main-one-null';main.write_bytes(t);main.chmod(0o755);assert len(info(t)['runtime']['tail'])==1
q=w/'guest/usr/bin/qemu-mipsel-static';root=w/'guest/cross-mips/prefix/usr/mipsel-linux-gnu';D=['--add-debug-tag'];P=['--force-rpath','--set-rpath','$ORIGIN/lib'];out={}
def invoke(k,editor,src,flags):
 b=src.read_bytes();dst=w/(k+'.out');dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
 r=subprocess.run([stage/editor,*flags,'--output',dst,src],capture_output=True);z=dst.read_bytes();assert b==src.read_bytes()
 row=dict(rc=r.returncode,stderr=r.stderr.decode(),source=sha(b),output=sha(z));out[k]=row
 if r.returncode:assert z==b'SENTINEL' and dst.stat().st_mode&511==0o640;row['sentinelMode']='0640';return None
 row['views']=info(z);return dst
pkg=w/'pkg';(pkg/'lib').mkdir(parents=True)
def guests(k,program,foo,expect_local=False):
 for file,name in [(program,'main'),(foo,'lib/libfoo.so'),(w/'libbar','lib/libbar.so')]:
  shutil.copyfile(file,pkg/name);(pkg/name).chmod(0o755)
 def guest(path):
  opt=[] if expect_local else ['-E','LD_LIBRARY_PATH='+str(path/'lib')]
  r=subprocess.run([q,'-L',root,*opt,path/'main'],capture_output=True,env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD')});return [r.returncode,r.stdout.decode(),r.stderr.decode()]
 a=guest(pkg);m=w/'moved';pkg.rename(m)
 try:
  b=guest(m);provider=m/'lib/libbar.so';hold=m/'held';provider.rename(hold)
  try:c=guest(m)
  finally:hold.rename(provider)
 finally:m.rename(pkg)
 out['guest-'+k]=[a,b,c];assert [a[0],b[0],c[0]]==[46,46,127],(k,a,b,c)
vm=json.loads((w/'normal-vm.json').read_text())
for label in ['free','neighbor','owned-size','owned-padding']:
 src=w/'input'/(label+'.so');guests('src-'+label,w/'source',src)
 for ed in ['previous','candidate','reference']:
  k=ed+'-'+label;dst=invoke(k,ed,src,D);prev=info(src.read_bytes());assert len(prev['runtime']['tail'])==1
  if ed=='previous':assert dst is None
  if ed=='candidate':
   assert bool(dst)==(label in ['free','neighbor']) and out[k]['rc']==vm[label]['exit'];assert dst is None or out[k]['output']==vm[label]['sha']
  if dst:
   v=out[k]['views']
   for key in ['runtime','nominal']:
    if ed=='candidate':assert v[key]['rows']==[(21,0)]+prev[key]['rows']
    assert any(t==21 for t,_ in v[key]['rows'])
   guests(k,w/'source',dst)
   if ed=='candidate':
    assert v['extents']==[232]*3 and prev['extents']==[224]*3
    repeat=invoke(k+'-repeat',ed,dst,D);assert repeat and repeat.read_bytes()==dst.read_bytes()
guests('main-source',main,w/'libfoo')
for ed in ['previous','candidate','reference']:
 single=invoke(ed+'-relative',ed,main,D)
 for label,flags in [('df',D+P),('fd',P+D),('path',P)]:
  dst=invoke(ed+'-'+label,ed,main,flags)
  if dst:guests(ed+'-'+label,dst,w/'input/free.so',True)
 if single:
  assert out[ed+'-relative']['views']['runtime']['rel']==info(t)['runtime']['rel']
  if ed=='candidate':assert len(out[ed+'-relative']['views']['runtime']['rel'])==1
  guests(ed+'-single',single,w/'libfoo')
  again=invoke(ed+'-relative-repeat',ed,single,D)
  if ed=='candidate':assert again and again.read_bytes()==single.read_bytes()
  serial=invoke(ed+'-dp-serial',ed,single,P)
  if serial:guests(ed+'-dp-serial',serial,w/'input/free.so',True)
 path=w/(ed+'-path.out')
 if out[ed+'-path']['rc']==0:
  serial=invoke(ed+'-pd-serial',ed,path,D)
  if serial:guests(ed+'-pd-serial',serial,w/'input/free.so',True)
(w/'results.json').write_text(json.dumps(out,indent=2)+'\n')
