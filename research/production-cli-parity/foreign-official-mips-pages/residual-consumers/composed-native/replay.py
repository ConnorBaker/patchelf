"""Native public-command controls; fixtures come only from pinned Git bytes."""
import argparse, gzip, hashlib, json, shutil, struct, subprocess, tempfile
from pathlib import Path
P=argparse.ArgumentParser()
for name in ['repository','editor','qemu','sysroot','output']:P.add_argument('--'+name,type=Path,required=True)
P.add_argument('--baseline',type=Path,required=True)
P.add_argument('--reader',type=Path,required=True)
P.add_argument('--append',action='store_true',help='also require the composed-request successor')
a=P.parse_args();sha=lambda b:hashlib.sha256(b).hexdigest();prefix='research/production-cli-parity/foreign-official-mips-pages/'
def archived(name):return gzip.decompress(subprocess.check_output(['git','-C',a.repository,'show','471decca:'+prefix+'version-filename-origin/'+name+'.gz']))
def elf(b):
 ph,sh=struct.unpack_from('<II',b,28);ps,pn,ss,sn=struct.unpack_from('<4H',b,42)
 p=[struct.unpack_from('<8I',b,ph+i*ps) for i in range(pn)];s=[struct.unpack_from('<10I',b,sh+i*ss) for i in range(sn)]
 di=next(i for i,r in enumerate(s) if r[1]==6);d=s[di];pi=d[6];pool=s[pi];strings=b[pool[4]:pool[4]+pool[5]];rows=list(struct.iter_unpack('<II',b[d[4]:d[4]+d[5]]));stop=next(i for i,r in enumerate(rows) if r[0]==0)
 spell=lambda i:strings[i:].split(b'\0',1)[0].decode('ascii');tag,ix=next((t,i) for t,i in rows[:stop] if t in [15,29]);refs=[(t,spell(i)) for t,i in rows[stop+1:] if t in [1,14,15,29]]
 return dict(phoff=ph,shoff=sh,ps=ps,ss=ss,programs=p,sections=s,dynamic=d,pool=pool,poolIndex=pi,rows=rows,stop=stop,index=ix,text=spell(ix),tag=tag,refs=refs,tail=rows[stop+1:])
def alias(data,which,layer):
 b=bytearray(data);u=lambda o:struct.unpack_from('<I',b,o)[0];put=lambda o,n:struct.pack_into('<I',b,o,n);sh=u(32);ss,n=struct.unpack_from('<HH',b,46);sec=next(sh+j*ss for j in range(n) if u(sh+j*ss+4)==0x6ffffffe);pool=u(sh+u(sec+24)*ss+16);origin=u(sec+16);size=u(sec+20);field=origin+4
 if which=='aux':
  aux=origin+u(origin+8)
  while b[pool+u(aux+8):].split(b'\0',1)[0]!=b'GLIBC_2.34':aux+=u(aux+12)
  field=aux+8
 name=b'libc.so.6' if which=='provider' else b'GLIBC_2.34';at=b.index(b'/nonexistent\0');index=at-pool;off=12-len(name);b[at:at+12]=b'/'+b'x'*(off-1)+name
 if layer!='both':
  new=len(b);b+=b[origin:origin+size];put(sec+16,new)
  if layer=='linked':field=new+field-origin
 put(field,index+off);return b
results=[]
with tempfile.TemporaryDirectory(prefix='mips-backing-replay-') as tmp:
 w=Path(tmp);(w/'libs').mkdir()
 for name in ['libfoo','libbar']:(w/'libs'/(name+'.so')).write_bytes(archived(name))
 original=archived('source');e=elf(original);cut=next(p[1]+p[4] for p in e['programs'] if p[0]==1 and p[2]<=e['pool'][3]<p[2]+p[4]);assert cut==0x7d8
 def guest(path,providers=False):
  cmd=[a.qemu,'-L',a.sysroot]
  if providers:cmd+=['-E','LD_LIBRARY_PATH='+str(w/'libs')]
  r=subprocess.run([*cmd,path],capture_output=True,text=True);return dict(status=r.returncode,stdout=r.stdout,stderr=r.stderr)
 def command(name,b,force,text,operation='set',expect=True,retained=True):
  src=w/(name+'.elf');out=w/(name+'.out');src.write_bytes(b);src.chmod(0o755)
  cmd=[a.editor]+(['--force-rpath'] if force else [])+['--'+operation+'-rpath',text,'--output',out,src]
  run=subprocess.run(cmd,capture_output=True,text=True);r=dict(case=name,source=sha(b),force=force,operation=operation,request=text,status=run.returncode,stderr=run.stderr,published=out.exists(),sourceUnchanged=src.read_bytes()==b)
  assert r['sourceUnchanged'] and (run.returncode==0)==expect
  if expect:
   new=out.read_bytes();old,n=elf(b),elf(new);wanted=old['text']+':'+text if operation=='add' else text
   r.update(output=sha(new),fileSize=len(new),pool=[n['pool'][4],n['pool'][3],n['pool'][5]],selected=[n['tag'],n['text']],tailUnchanged=old['tail']==n['tail'],retained=old['refs']==n['refs'],originalIndex=new[n['pool'][4]+old['index']:n['pool'][4]+n['pool'][5]].split(b'\0',1)[0].decode('ascii'),guest=guest(out),guestWithProviders=guest(out,True))
   assert n['tag']==(15 if force else 29) and n['text']==wanted and r['tailUnchanged'] and (not retained or r['retained'])
   assert r['guestWithProviders']['status']==46 and r['guest']['status']==(46 if force else 127)
  if name.endswith(('-set','-add')):
   prior=w/(name+'.prior');sentinel=b'untouched';prior.write_bytes(sentinel);cmd[0]=a.baseline;cmd[-2]=prior
   prev=subprocess.run(cmd,capture_output=True,text=True)
   assert src.read_bytes()==b and (prev.returncode==0)==(not force)
   matched=(prior.read_bytes()==new) if not prev.returncode else (prior.read_bytes()==sentinel)
   assert matched
   status=subprocess.run([a.reader,src,out,str(15 if force else 29),wanted],capture_output=True,text=True)
   assert status.returncode==0,(name,status)
   r.update(beforeStatus=prev.returncode,beforeStderr=prev.stderr,beforeOutput=sha(prior.read_bytes()) if not prev.returncode else None,beforeSentinel=bool(prev.returncode) and matched,reader=status.stdout)
  results.append(r);return out
 cases={}
 for occupied in [False,True]:
  for kind,tag in [('zero',0),('unknown',0x6000ffff),('needed',1),('soname',14),('rpath',15),('runpath',29)]:
   b=bytearray(original);b[cut]=int(occupied)
   if tag:struct.pack_into('<II',b,e['dynamic'][4]+8*(e['stop']+1),tag,e['index'])
   name=('occupied-' if occupied else 'free-')+kind;cases[name]=b
   for force in [False,True]:command(name+('-forced' if force else '-ordinary'),b,force,'$ORIGIN/libs')
 for which,layer in [('provider','both'),('provider','linked'),('provider','loaded'),('aux','both')]:command(which+'-'+layer,alias(cases['occupied-needed'],which,layer),True,'$ORIGIN/libs')
 if a.append:
  for occupied in [False,True]:
   for kind in ['needed','suffix','provider']:
    b=bytearray(alias(cases['free-needed'],'provider','both') if kind=='provider' else cases['free-needed']);b[cut]=int(occupied)
    if kind=='suffix':struct.pack_into('<II',b,e['dynamic'][4]+8*(e['stop']+2),14,e['index']+4)
    old=elf(b)['text']
    for force in [False,True]:
     for op in ['add','set']:command(('occupied-' if occupied else 'free-')+kind+f'-{force}-{op}',b,force,'$ORIGIN/libs' if op=='add' else old+':$ORIGIN/libs',op)
 # Source-loadable controls deliberately outside this allocation policy.
 for kind in ['page-overlap','cut-overlap']:
  b=bytearray(cases['occupied-needed']);offset,address,length=(0x800,0x400800,16) if kind=='page-overlap' else (cut-8,0x400000+cut-8,32);struct.pack_into('<8I',b,e['phoff']+10*e['ps'],1,offset,address,address,length,length,5,4096)
  command(kind,b,True,'$ORIGIN/libs',expect=False);p=w/(kind+'.elf');assert guest(p,True)['status']==46
 for alignment in [131072,262144]:
  b=bytearray(cases['occupied-needed'])
  for i,p in enumerate(e['programs']):
   if p[1]>=cut:struct.pack_into('<I',b,e['phoff']+i*e['ps']+4,p[1]+65536)
  for i,s in enumerate(e['sections']):
   if s[4]>=cut:struct.pack_into('<I',b,e['shoff']+i*e['ss']+16,s[4]+65536)
  struct.pack_into('<I',b,32,e['shoff']+65536);struct.pack_into('<I',b,e['phoff']+5*e['ps']+28,alignment);b=b[:cut]+bytearray(65536)+b[cut:];b[cut]=1
  name='larger-align-'+str(alignment);command(name,b,True,'$ORIGIN/libs',expect=False);assert guest(w/(name+'.elf'),True)['status']==46
 # A genuine nonempty runtime REL table, using this same ordinary allocator.
 prepared=w/'provider-prepared.so'
 r=subprocess.run([a.editor,'--force-rpath','--set-rpath','/nonexistent','--output',prepared,w/'libs/libfoo.so'],capture_output=True,text=True);assert r.returncode==0
 pb=bytearray(prepared.read_bytes());pe=elf(pb);load=next(p for p in pe['programs'] if p[0]==1 and p[2]<=pe['pool'][3]<p[2]+p[4]);pcut=load[1]+load[4];assert pb[pcut]==0;pb[pcut]=1
 ps=w/'provider-occupied.so';ps.write_bytes(pb);po=w/'provider-grown.so'
 r=subprocess.run([a.editor,'--force-rpath','--set-rpath','$ORIGIN/libss','--output',po,ps],capture_output=True,text=True);assert r.returncode==0
 def relbytes(data):
  z=elf(data);rows=dict(z['rows'][:z['stop']]);addr,size=rows[17],rows[18]
  owners=[p for p in z['programs'] if p[0]==1 and p[2]<=addr and addr+size<=p[2]+p[4]];assert len(owners)==1
  p=owners[0];offset=p[1]+addr-p[2];return data[offset:offset+size]
 oldrel,newrel=relbytes(pb),relbytes(po.read_bytes());assert len(oldrel)==32 and oldrel==newrel
 app=w/'provider-run';(app/'libs/libss').mkdir(parents=True);shutil.copyfile(w/'free-zero-ordinary.out',app/'main');(app/'main').chmod(0o755);shutil.copyfile(w/'libs/libbar.so',app/'libs/libss/libbar.so');shutil.copyfile(prepared,app/'libs/libfoo.so');before=guest(app/'main');shutil.copyfile(po,app/'libs/libfoo.so');after=guest(app/'main');assert before['status']==127 and after['status']==46
 results.append(dict(case='occupied-provider-rel',source=sha(pb),output=sha(po.read_bytes()),fileSize=len(po.read_bytes()),sourceRelBytes=len(oldrel),retainedRel=sha(oldrel),before=before,after=after))
record=dict(editor=sha(a.editor.read_bytes()),fixture='471decca',results=results)
a.output.write_text(json.dumps(record,indent=2)+'\n');print('PASS',len(results))
