"""Real ordinary CLI comparison; inputs, output slots and tools are independently pinned."""
from pathlib import Path
import argparse, hashlib, json, os, struct, subprocess as sp
p=argparse.ArgumentParser()
for k in ['candidate','upstream','arm','s390x','native','out']:p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--guest-root',type=Path)
p.add_argument('--arm-client',type=Path)
p.add_argument('--s390x-client',type=Path)
a=p.parse_args();D=a.out.resolve();D.mkdir(parents=True,exist_ok=False)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def decode(path):
 b=path.read_bytes();wide=b[4]==2;en='>'if b[5]==2 else '<';word='Q'if wide else'I'
 rd=lambda at,fmt:struct.unpack_from(en+fmt,b,at)
 shoff=rd(40 if wide else 32,word)[0];stride,count,ns=rd(58 if wide else 46,'HHH')
 rows=[rd(shoff+i*stride,'IIQQQQIIQQ'if wide else'IIIIIIIIII')for i in range(count)]
 st=b[rows[ns][4]:rows[ns][4]+rows[ns][5]]
 sections={st[s[0]:].split(b'\0')[0]: (i,s)for i,s in enumerate(rows)}
 sy=sections[b'.dynsym'][1];vs=sections[b'.gnu.version'][1];ds=sections[b'.dynstr'][1];pool=b[ds[4]:ds[4]+ds[5]];width=24 if wide else 16
 names=[pool[rd(sy[4]+i*width,'I')[0]:].split(b'\0')[0]for i in range(sy[5]//width)]
 values=list(rd(vs[4],'H'*(vs[5]//2)))
 phoff=rd(32 if wide else 28,word)[0];phstride,phcount=rd(54 if wide else 42,'HH')
 ph=[rd(phoff+i*phstride,'IIQQQQQQ'if wide else'IIIIIIII')for i in range(phcount)]
 segments=[(r[0],r[2],r[3],r[5])if wide else(r[0],r[1],r[2],r[4])for r in ph]
 dyn=[r for r in segments if r[0]==2];assert len(dyn)==1;_,at,_,length=dyn[0];dynamic=[]
 for j in range(length//(16 if wide else 8)):
  tag,value=rd(at+j*(16 if wide else 8),'QQ'if wide else'II')
  if tag==0:break
  dynamic.append((tag,value))
 root=[v for k,v in dynamic if k==0x6ffffff0];assert len(root)==1
 places=[offset+root[0]-va for kind,offset,va,length in segments if kind==1 and va<=root[0]and root[0]+len(names)*2<=va+length];assert len(set(places))==1
 runtime_values=list(rd(places[0],'H'*len(names)))
 return dict(runtime_values=runtime_values,b=b,wide=wide,en=en,word=word,sections=sections,shoff=shoff,stride=stride,names=names,values=values,sy=sy,vs=vs,ds=ds,width=width)
def fixture(original,arch,variant):
 x=decode(original);b=bytearray(x['b']);idx=x['names'].index(b'malloc');vs=x['vs'];cell=vs[4]+idx*2;en=x['en'];wide=x['wide'];word=x['word'];request=b'malloc'
 if variant=='absent':request=b'not_present_in_this_library'
 if variant=='already-global':request=b'zlibVersion'
 if variant=='empty-name':request=b''
 if variant=='hidden':struct.pack_into(en+'H',b,cell,x['values'][idx]|0x8000)
 if variant in ['duplicate','raw','replacement-distinct','file-raw','file-counted']:
  nameoff=struct.unpack_from(en+'I',b,x['sy'][4]+idx*x['width'])[0]
  if variant=='duplicate':struct.pack_into(en+'I',b,x['sy'][4]+7*x['width'],nameoff)
  else:
   b[x['ds'][4]+nameoff]=255
   request=b'\xef\xbf\xbdalloc'if variant=='replacement-distinct'else b'\xffalloc'
 if variant=='size-mismatch':
  i,_=x['sections'][b'.gnu.version'];struct.pack_into(en+word,b,x['shoff']+i*x['stride']+(32 if wide else 20),vs[5]-2)
 if variant.startswith('opaque-'):
  phoff=struct.unpack_from(en+word,b,32 if wide else 28)[0];stride,count=struct.unpack_from(en+'HH',b,54 if wide else 42)
  slots=[phoff+i*stride for i in range(count)if struct.unpack_from(en+'I',b,phoff+i*stride)[0]==0x6474e551];assert len(slots)==1;at=slots[0]
  struct.pack_into(en+'I',b,at,0x6ffea000)
  off=cell+(1 if en=='<'else 0)if variant=='opaque-equal'else cell+(0 if en=='<'else 1)
  struct.pack_into(en+word,b,at+(8 if wide else 4),off);struct.pack_into(en+word,b,at+(32 if wide else 16),1)
 if variant=='split-linked':
  i,_=x['sections'][b'.gnu.version'];new=len(b);b.extend(b[vs[4]:vs[4]+vs[5]]);struct.pack_into(en+word,b,x['shoff']+i*x['stride']+(24 if wide else 16),new)
 src=D/(arch+'-'+variant+'.so');src.write_bytes(b)
 operand=request
 if variant.startswith('file-'):
  filename=os.fsencode(D/arch)+b'-operand-\xfe';body=request+(b'\0suffix'if variant=='file-counted'else b'');open(filename,'wb').write(body);operand=b'@'+filename;request=body
 return src,request,operand
cases=[]
variants=['selected','absent','already-global','duplicate','raw','replacement-distinct','file-raw','file-counted','empty-name','hidden','size-mismatch','opaque-equal','opaque-conflict','split-linked']
for arch,original in [('arm',a.arm),('s390x',a.s390x),('native',a.native)]:
 for variant in variants:
  src,request,operand=fixture(original,arch,variant);old=decode(src);initial=digest(src)
  for mode,exe in [('candidate',a.candidate),('upstream',a.upstream)]:
   dst=D/(arch+'-'+variant+'-'+mode+'.so');dst.write_bytes(b'sentinel')
   cmd=[os.fsencode(exe),b'--clear-symbol-version',operand,b'--output',os.fsencode(dst),os.fsencode(src)]
   r=sp.run(cmd,capture_output=True,timeout=30);assert digest(src)==initial
   row=dict(arch=arch,variant=variant,mode=mode,code=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.decode(errors='backslashreplace'),source_sha256=initial,output_sha256=digest(dst),request=request.hex())
   if variant=='size-mismatch' or mode=='candidate' and (variant=='opaque-conflict' or arch=='native' and variant=='split-linked'):
    assert r.returncode!=0 and dst.read_bytes()==b'sentinel';row['expected_refusal']=True
   else:
    assert r.returncode==0,(arch,variant,mode,row['stderr']);now=decode(dst);expected=[1 if n==request else v for n,v in zip(old['names'],old['values'])]
    assert now['names']==old['names'] and now['values']==expected,(arch,variant,mode)
    if mode=='candidate':
     allowed={old['vs'][4]+2*i+j for i,n in enumerate(old['names'])if n==request for j in [0,1]}
     assert len(now['b'])==len(old['b'])and all(x==y or i in allowed for i,(x,y)in enumerate(zip(old['b'],now['b'])))
     again=sp.run([os.fsencode(exe),b'--clear-symbol-version',operand,os.fsencode(dst)],capture_output=True,timeout=30);assert again.returncode==0 and digest(dst)==row['output_sha256']
    row['selected']=[i for i,n in enumerate(old['names'])if n==request];row['identity']=old['b']==now['b'];row['runtime_before']=old['runtime_values'];row['runtime_after']=now['runtime_values']
    if variant=='split-linked':assert now['runtime_values']==old['runtime_values']
   cases.append(row);(D/'results.json').write_text(json.dumps(cases,indent=2))
# Existing real guests load pristine and changed libraries; synthetic name-alias fixtures are not loader evidence.
guests=[]
if a.guest_root:
 for arch,triple,sub,ld,client in [('arm','arm-linux-gnueabihf','armhf','ld-linux-armhf.so.3',a.arm_client),('s390x','s390x-linux-gnu','s390x','ld64.so.1',a.s390x_client)]:
  assert client is not None;lib=a.guest_root/sub/'usr/lib'/triple;q=a.guest_root/'usr/bin'/('qemu-'+arch+'-static')
  for variant in ['selected','split-linked']:
   for mode in ['source','candidate','upstream']:
    src=D/(arch+'-'+variant+(''if mode=='source'else '-'+mode)+'.so');stage=D/'guest'/arch/variant/mode;stage.mkdir(parents=True);(stage/'libz.so.1').symlink_to(src)
    cmd=[q,lib/ld,'--inhibit-cache','--library-path',str(stage)+':'+str(lib),client]
    if arch=='arm':cmd.extend([src,'libz.so.1'])
    r=sp.run(list(map(str,cmd)),capture_output=True,text=True,timeout=20);assert r.returncode==0,(arch,variant,mode,r.stderr)
    if arch=='arm':assert r.stdout=='1.3.1'
    guests.append(dict(arch=arch,variant=variant,mode=mode,code=r.returncode,stdout=r.stdout,stderr=r.stderr))
(D/'guests.json').write_text(json.dumps(guests,indent=2))
(D/'tools.json').write_text(json.dumps({k:dict(path=str(v),sha256=digest(v))for k,v in vars(a).items()if isinstance(v,Path)and v.is_file()},indent=2))
print('PASS',len(cases),'ordinary commands;',len(guests),'loaded clients')
