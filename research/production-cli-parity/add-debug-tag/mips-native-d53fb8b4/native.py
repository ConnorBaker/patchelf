from pathlib import Path as P
import subprocess as sp,sys,os,struct,hashlib,json,shutil
w=P(sys.argv[1]).resolve()
old=[w.parent/'previous'];up=[w.parent/'reference'];vm=[w.parent/'candidate']
env=dict(os.environ);H=lambda b:hashlib.sha256(b).hexdigest()
def layout(b):
 u=lambda i:struct.unpack_from('<I',b,i)[0];h=lambda i:struct.unpack_from('<H',b,i)[0]
 ph=[u(28)+i*h(42) for i in range(h(44))];sh=[u(32)+i*h(46) for i in range(h(48))]
 d=next(s for s in sh if u(s+4)==6);p=next(p for p in ph if u(p)==2)
 return u,d,p
def rows(b):
 u,d,p=layout(b)
 def table(o,n,addr):
  t=list(struct.iter_unpack('<II',b[o:o+n]));i=next(i for i,r in enumerate(t) if r[0]==0)
  return {'rows':t[:i],'rel':[ (addr+8*j+v)%(2**32) for j,(k,v) in enumerate(t[:i]) if k==0x70000035],'tail':t[i:]}
 return [table(u(d+16),u(d+20),u(d+12)),table(u(p+4),u(p+16),u(p+8))]
def make(name,source,kind):
 b=bytearray((w/source).read_bytes());u,d,p=layout(b);o,n=u(d+16),u(d+20);t=rows(b)[0]['rows'];end=len(t)*8
 if kind=='dormant':struct.pack_into('<II',b,o+end+16,21,73)
 if kind=='full':
  for pos in [d+20,p+16,p+20]:struct.pack_into('<I',b,pos,end+8)
 if kind=='relative':
  i=next(i for i,r in enumerate(t) if r[0]==21)*8;b[o+i:o+end]=b[o+i+8:o+end+8]
 (w/name).write_bytes(b);(w/name).chmod(0o755)
make('dormant','libfoo','dormant');make('full','libfoo','full');make('relative','source','relative')
D=['--add-debug-tag'];PTH=['--force-rpath','--set-rpath','$ORIGIN/lib']
results={}
def invoke(actor,file,args,key):
 target=w/key;target.write_bytes(b'SENTINEL');target.chmod(0o640);original=(w/file).read_bytes();r=sp.run([*actor,*args,'--output',target,w/file],env=env,capture_output=True);b=target.read_bytes();results[key]=dict(rc=r.returncode,err=r.stderr.decode(errors='replace'),src=H((w/file).read_bytes()),output=H(b),unchanged=b==b'SENTINEL')
 assert (w/file).read_bytes()==original
 if r.returncode:assert b==b'SENTINEL' and target.stat().st_mode&511==0o640
 if not r.returncode:results[key]['views']=rows(b)
 return r.returncode
for file in ['source','libfoo','libbar','relative','dormant','full']:
 results['input-'+file]={'views':rows((w/file).read_bytes()),'sha':H((w/file).read_bytes())}
 for actor,name in [(old,'base'),(up,'cpp'),(vm,'lean')]:
  rc=invoke(actor,file,D,name+'-'+file)
  if name=='base':assert rc and results[name+'-'+file]['unchanged']
  if name=='lean' and file=='full':assert rc and results[name+'-'+file]['unchanged']
  if name=='lean' and file!='full':assert not rc
 if file!='full':
  oldr=rows((w/file).read_bytes());newr=rows((w/('lean-'+file)).read_bytes())
  for a,b in zip(oldr,newr):
   if any(k==21 for k,v in a['rows']):assert (w/file).read_bytes()==(w/('lean-'+file)).read_bytes()
   else:
    exp=[(21,0)]+[(k,(v-8)%2**32 if k==0x70000035 else v) for k,v in a['rows']];assert b['rows']==exp and a['rel']==b['rel']
    if file=='dormant':assert (21,73) in b['tail']
for file in ['source','relative']:
 for act,name in [(vm,'lean'),(up,'cpp')]:
  for args,k in [(D+PTH,'df'),(PTH+D,'fd'),(PTH,'path')]:
   invoke(act,file,args,name+'-'+file+'-'+k)
  for k,first,args in [('serial-pd','path',D),('serial-dp','debug',PTH)]:
   f=name+'-'+file+('-path' if first=='path' else '')
   if results[f]['rc']==0:invoke(act,f,args,name+'-'+file+'-'+k)
pkg=w/'package';(pkg/'lib').mkdir(exist_ok=True,parents=True)
q=w/'guest/usr/bin/qemu-mipsel-static';root=w/'guest/cross-mips/prefix/usr/mipsel-linux-gnu'
for key,application,f,b,ld in [('original','source','libfoo','libbar',True),('added','lean-relative','lean-libfoo','lean-libbar',True),('group','lean-relative-fd','lean-libfoo','lean-libbar',False),('absent-provider','lean-relative-fd','lean-libfoo',None,False)]:
 if ('rc' in results.get(application,{}) and results[application]['rc']):continue
 for src,dst in [(application,pkg/'program'),(f,pkg/'lib/libfoo.so'),(b,pkg/'lib/libbar.so')]:
  if src:shutil.copy(w/src,dst);dst.chmod(0o755)
  else:dst.unlink(missing_ok=True)
 r=sp.run([q,'-L',root,*(['-E','LD_LIBRARY_PATH='+str(pkg/'lib')] if ld else []),pkg/'program'],capture_output=True)
 results['guest-'+key]={'rc':r.returncode,'err':r.stderr.decode(errors='replace')}

assert [results['guest-'+x]['rc'] for x in ('original','added','group','absent-provider')]==[46,46,46,127]
for label in ['lean','cpp']:
 for file in ['source','relative']:
  hashes=[results[label+'-'+file+'-'+k]['output'] for k in ['df','fd','serial-pd','serial-dp']]
  assert len(set(hashes))==1
for key,res in json.loads((w/'vm.json').read_text()).items():
 if key.startswith('guest-'):assert res['rc']==results[key]['rc']
 else:assert res==json.loads(json.dumps(results[key])),key
(w/'native.json').write_text(json.dumps(results,indent=2)+'\n')
