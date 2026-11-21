import argparse,ast,gzip,hashlib,json,os,shutil,struct,subprocess,tempfile
from pathlib import Path
P=argparse.ArgumentParser()
for n in ['repo','baseline','candidate','qemu','sysroot','output']:P.add_argument('--'+n,type=Path,required=True)
P.add_argument('--upstream',type=Path);P.add_argument('--observer',type=Path);P.add_argument('--lean',type=Path)
a=P.parse_args();tmp=tempfile.TemporaryDirectory(prefix='mips-growth-focus-');w=Path(tmp.name);repo=a.repo
base='research/production-cli-parity/foreign-official-mips-pages/'
def member(rev,name):return gzip.decompress(subprocess.check_output(['git','-C',repo,'show',rev+':'+base+name]))
def sha(b):return hashlib.sha256(b).hexdigest()
env={k:v for k,v in os.environ.items() if k not in ['LD_LIBRARY_PATH','QEMU_SET_ENV','QEMU_LD_PREFIX']}
def run(argv):
 r=subprocess.run(list(map(str,argv)),env=env,capture_output=True)
 return {'args':list(map(str,argv)),'status':r.returncode,'stdout':r.stdout.decode(errors='replace'),'stderr':r.stderr.decode(errors='replace')}
def mod(src,which,layer):
 b=bytearray(src);e='<' if b[5]==1 else '>';u=lambda off:struct.unpack_from(e+'I',b,off)[0];U=lambda off,n:struct.pack_into(e+'I',b,off,n)
 sh=u(32);stride,n=struct.unpack_from(e+'HH',b,46)
 sec=next(sh+j*stride for j in range(n) if u(sh+j*stride+4)==0x6ffffffe)
 pool=u(sh+u(sec+24)*stride+16);orig=u(sec+16);size=u(sec+20)
 field=orig+4
 if which=='aux':
  aux=orig+u(orig+8)
  while b[pool+u(aux+8):].split(b'\0',1)[0]!=b'GLIBC_2.34':aux+=u(aux+12)
  field=aux+8
 label=b'libc.so.6' if which=='provider' else b'GLIBC_2.34'
 at=b.index(b'/nonexistent\0');ix=at-pool;off=12-len(label);b[at:at+12]=b'/'+b'x'*(off-1)+label
 if layer!='both':
  new=len(b);b+=b[orig:orig+size];U(sec+16,new)
  if layer=='linked': field=new+field-orig
 U(field,ix+off)
 return bytes(b)
def geometry(b):
 e='<' if b[5]==1 else '>';u=lambda off:struct.unpack_from(e+'I',b,off)[0]
 sh=u(32);stride,n=struct.unpack_from(e+'HH',b,46)
 dyn=next(sh+j*stride for j in range(n)if u(sh+j*stride+4)==6);pool=sh+stride*u(dyn+24)
 return {'fileSize':len(b),'poolFile':u(pool+16),'poolVA':u(pool+12),'poolSize':u(pool+20)}
original=member('471decca','version-filename-origin/source.gz');gap=bytearray(original);gap[0x7d8]=1
cases=[('ordinary-growth',original,'$ORIGIN/libss',True),('growth13',original,'$ORIGIN/libss',True),('provider-alias',mod(original,'provider','both'),'$ORIGIN/libs',True),('provider-linked',mod(original,'provider','linked'),'$ORIGIN/libs',True),('provider-loaded',mod(original,'provider','loaded'),'$ORIGIN/libs',True),('aux-alias',mod(original,'aux','both'),'$ORIGIN/libs',True),('occupied-gap',bytes(gap),'$ORIGIN/libss',False)]
providers={n:member('471decca','version-filename-origin/'+n+'.gz')for n in ['libfoo','libbar']}
qemu=a.qemu;sysroot=a.sysroot
tools={'baseline':a.baseline,'candidate':a.candidate}
if a.upstream:tools['upstream']=a.upstream
result={'binaries':{n:sha(p.read_bytes())for n,p in tools.items()},'cases':[]}
for name,b,req,accept in cases:
 for label,editor in tools.items():
  d=w/'focus'/name/label;d.mkdir(parents=True,exist_ok=True);src=d/'source';src.write_bytes(b);src.chmod(0o755)
  dest=d/'install';dest.mkdir();libs=dest/req.split('/')[-1];libs.mkdir()
  for n,v in providers.items():(libs/(n+'.so')).write_bytes(v)
  output=dest/'program';guest=lambda f,*opts:run([qemu,'-L',sysroot,*opts,f])
  before=guest(src,'-E','LD_LIBRARY_PATH='+str(libs))
  mode=[] if name=='ordinary-growth' else ['--force-rpath']
  command=run([editor,*mode,'--set-rpath',req,'--output',output,src])
  row={'case':name,'editor':label,'sourceSHA':sha(b),'sourceGeometry':geometry(b),'request':req,'originalGuest':before,'command':command,'sourceUnchanged':src.read_bytes()==b}
  if command['status']==0:
   row['outputSHA']=sha(output.read_bytes());row['outputGeometry']=geometry(output.read_bytes());row['print']=run([editor,'--print-rpath',output]);row['guest']=guest(output)
   if label=='candidate' and a.observer:
    row['actualReadings']=run([a.lean,'--run',a.observer,src,output]);assert row['actualReadings']['status']==0,row['actualReadings']
   moved=d/'moved';dest.rename(moved);row['relocatedGuest']=guest(moved/'program');row['withProviders']=guest(moved/'program','-E','LD_LIBRARY_PATH='+str(moved/req.split('/')[-1]))
   row['repeated']=run([editor,*mode,'--set-rpath',req,'--output',d/'repeat',moved/'program'])
   row['repeatIdentity']=row['repeated']['status']==0 and (d/'repeat').read_bytes()==(moved/'program').read_bytes()
  else:
   row['absent']=not output.exists();output.write_bytes(b'sentinel');output.chmod(0o640)
   again=run([editor,'--force-rpath','--set-rpath',req,'--output',output,src]);row['sentinel']=output.read_bytes()==b'sentinel' and output.stat().st_mode&0o777==0o640 and again['status']==command['status']
  result['cases'].append(row)
  a.output.write_text(json.dumps(result,indent=2)+'\n')
  print(name,label,command['status'],command['stderr'].strip(),row.get('guest',{}).get('status'),flush=True)
  assert row['sourceUnchanged'] and before['status']==46,row
  if label=='candidate':
   assert (command['status']==0)==accept,row
   if accept:assert row['guest']['status']==(127 if name=='ordinary-growth' else 46) and row['relocatedGuest']['status']==(127 if name=='ordinary-growth' else 46) and row['withProviders']['status']==46 and row['print']['stdout']==req+'\n' and row['repeatIdentity'],row
   else:assert row['absent'] and row['sentinel'],row

# Matched historical branches retain exact result/errors and full emitted bytes.
pt=struct.unpack_from('<I',original,28)[0];pn=struct.unpack_from('<H',original,44)[0]
ph=[struct.unpack_from('<8I',original,pt+32*i)for i in range(pn)]
ip=next(row for row in ph if row[0]==3);interpreter=original[ip[1]:ip[1]+ip[4]].split(b'\0')[0].decode()
matched=[]
for name,req,extra in [('fitting','$ORIGIN/libs',[]),('append','/nonexistent:$ORIGIN/libs',[]),('keep','$ORIGIN/libss',['--no-clobber-old-sections']),('interpreter','$ORIGIN/libss',['--set-interpreter',interpreter]),('add-force','$ORIGIN/libss',[]),('add-default','$ORIGIN/libss',[])]:
 vals={};rr={}
 for label,editor in tools.items():
  d=w/'matched'/name/label;d.mkdir(parents=True);src=d/'source';src.write_bytes(original);out=d/'out'
  mode=[] if name=='add-default' else ['--force-rpath'];op='--add-rpath' if name.startswith('add-') else '--set-rpath'
  cmd=run([editor,*mode,*extra,op,req,'--output',out,src]);vals[label]=(cmd['status'],cmd['stdout'],cmd['stderr'],out.read_bytes()if out.exists()else None)
  rr[label]={'command':cmd,'outputSHA':sha(out.read_bytes())if out.exists()else None}
  if out.exists():
   folder=d/req.split('/')[-1];folder.mkdir()
   for n,v in providers.items():(folder/(n+'.so')).write_bytes(v)
   rr[label]['print']=run([editor,'--print-rpath',out]);rr[label]['guest']=run([qemu,'-L',sysroot,out]);rr[label]['withProviders']=run([qemu,'-L',sysroot,'-E','LD_LIBRARY_PATH='+str(folder),out])
   assert rr[label]['withProviders']['status']==46,(name,label,rr[label])
 if name=='add-default':
  assert vals['baseline'][0]!=0 and vals['candidate'][0]==0,(name,rr)
  assert rr['candidate']['print']['stdout']=='/nonexistent:$ORIGIN/libss\n' and rr['candidate']['guest']['status']==127,(name,rr)
  if a.upstream:assert rr['upstream']['print']['stdout']==rr['candidate']['print']['stdout'] and rr['upstream']['guest']['status']==127,(name,rr)
 else:assert vals['baseline']==vals['candidate'],(name,rr)
 matched.append({'name':name,'request':req,'extra':extra,'equal':vals['baseline']==vals['candidate'],'results':rr})
result['matchedHistorical']=matched;a.output.write_text(json.dumps(result,indent=2)+'\n')
print('five historical branches exact; default ADD supported extension checked with C++',flush=True)
tmp.cleanup()
