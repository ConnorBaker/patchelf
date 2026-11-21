"""Replay a versioned MIPS32 fitting change using the two recorded Git fixture sets."""
import argparse,gzip,hashlib,json,os,shutil,struct,subprocess,tempfile
from pathlib import Path
P=argparse.ArgumentParser()
for name in ['repo','baseline','candidate','upstream','qemu','sysroot','output']: P.add_argument(name,type=Path)
a=P.parse_args()
def member(rev,name):
 p='research/production-cli-parity/foreign-official-mips-pages/'+name
 return gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show',rev+':'+p]))
def sha(b):return hashlib.sha256(b).hexdigest()
def run(*args):
 r=subprocess.run(args,capture_output=True,env=env)
 return [r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')]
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
orig=member('471decca','version-filename-origin/source.gz')
sources={'ordinary':orig,'be':member('0be8af707','existing-path-6e/mipsbe-original.elf.gz')}
for which in ['provider','aux']:
 for layer in ['both','linked','loaded']:sources[which+'-'+layer]=mod(orig,which,layer)
def extra(src,case):
 b=bytearray(src);get=lambda n:struct.unpack_from('<I',b,n)[0];put=lambda n,v:struct.pack_into('<I',b,n,v)
 pt=get(28);pn=struct.unpack_from('<H',b,44)[0];ph=[pt+32*i for i in range(pn)]
 dynamic=next(i for i in ph if get(i)==2);base,length=get(dynamic+4),get(dynamic+16);slots={get(i):i for i in range(base,base+length,8) if get(i)}
 free=next(i for i in range(base,base+length,8) if get(i)==0);sh=get(32);n,names=struct.unpack_from('<HH',b,48)
 shstr=sh+40*names;st=get(shstr+16);pool=get(sh+40*9+16);vna=get(sh+40*11+16)
 page=(len(b)+4095)&~4095;va=0x1800000
 def addLoad(j,where,addr,size):
  struct.pack_into('<8I',b,j,1,where,addr,addr,size,size,4,4096)
 if case=='split':
  nbytes=get(sh+40*11+20);records=b[vna:vna+nbytes];a=page+4096-8;c=page+8192
  b+=bytes(c+nbytes-8-len(b));b[a:a+8]=records[:8];b[c:c+len(records)-8]=records[8:]
  addLoad(next(j for j in ph if get(j)==4),page,va,4096)
  addLoad(next(j for j in ph if get(j)==0),c,va+4096,len(records)-8);put(slots[0x6ffffffe]+4,va+4096-8)
  return bytes(b)
 gnu=case=='gnu-hash'
 if gnu:
  tab=get(sh+40*8+16);hashed=[]
  for i in range(1,12):
   name=b[pool+get(tab+i*16):].split(b'\0',1)[0];h=5381
   for c in name:h=(33*h+c)&0xffffffff
   hashed.append(h&~1)
  hashed[-1]|=1;words=[1,1,1,5,0xffffffff,1,*hashed];payload=struct.pack('<'+'I'*len(words),*words);stype,tag,link,info,sname=0x6ffffff6,0x6ffffef5,8,0,b'.gnu.hash'
 else:
  idx=b.index(b'libfoo.so\0')-pool;h=0
  for c in b'libfoo.so':
   h=(h<<4)+c;high=h&0xf0000000;h=(h^(high>>24))&~high
  payload=struct.pack('<HHHHIIIII',1,1,1,1,h,20,0,idx,0);stype,tag,link,info,sname=0x6ffffffd,0x6ffffffc,9,1,b'.gnu.version_d'
 b+=bytes(page-len(b))+payload;addLoad(next(j for j in ph if get(j)==0),page,va,len(payload))
 local=len(b);b+=payload
 namesOrig=bytes(b[st:st+get(shstr+20)]);anames=len(b);b+=namesOrig+sname+b'\0'
 put(shstr+16,anames);put(shstr+20,len(namesOrig)+len(sname)+1)
 newsec=sh+40*25
 struct.pack_into('<10I',b,newsec,len(namesOrig),stype,2,va,local,len(payload),link,info,4,0)
 struct.pack_into('<II',b,free,tag,va)
 if not gnu:struct.pack_into('<II',b,free+8,0x6ffffffd,1)
 return bytes(b)
for nm in ['split','gnu-hash','verdef']:sources[nm]=extra(orig,nm)
providers={name:member('471decca','version-filename-origin/'+name+'.gz') for name in ['libfoo','libbar']}
ed={'baseline':a.baseline,'candidate':a.candidate,'upstream':a.upstream};env={k:v for k,v in os.environ.items()if k not in ['LD_LIBRARY_PATH','QEMU_SET_ENV']};rows=[]
with tempfile.TemporaryDirectory() as dd:
 w=Path(dd)
 for name,b in sources.items():
  cases=[('short','$ORIGIN/lib'),('equal','$ORIGIN/libs'),('long','$ORIGIN/libss'),('identity','/nonexistent'),('append','/nonexistent:$ORIGIN/libs'),('default','$ORIGIN/libs'),('keep','$ORIGIN/libs')] if name in ('ordinary','be') else ([('equal','$ORIGIN/libs'),('compatible','/yylibc.so.6' if name.startswith('provider') else '/yGLIBC_2.34')] if name.startswith(('provider','aux')) else [('equal','$ORIGIN/libs')])
  for op,req in cases:
   for label,tool in ed.items():
    case=w/(name+'_'+op+'_'+label);dest=case/'install';dest.mkdir(parents=True);src=case/'source';src.write_bytes(b);src.chmod(0o755);folder=dest/(req.split('/')[-1] if '$ORIGIN/' in req else 'libs');folder.mkdir()
    for lib,data in providers.items():(folder/(lib+'.so')).write_bytes(data)
    guest=lambda p,*flags:run(a.qemu,'-L',a.sysroot,*flags,p)
    origGuest=guest(src,'-E','LD_LIBRARY_PATH='+str(folder)) if name!='be' else None
    out=dest/'program';sent=b'destination sentinel\n';flags=[] if op=='default' else ['--force-rpath'];flags+=['--no-clobber-old-sections']if op=='keep'else[]
    cmd=run(tool,*flags,'--set-rpath',req,'--output',out,src)
    r=dict(source=name,op=op,request=req,writer=label,command=cmd,sourceSHA=sha(b),unchanged=src.read_bytes()==b,originalGuest=origGuest)
    if cmd[0]:
     r['absent']=not out.exists()
     out.write_bytes(sent);out.chmod(0o640)
     repeat=run(tool,*flags,'--set-rpath',req,'--output',out,src)
     r['sentinel']=repeat==cmd and out.read_bytes()==sent and (out.stat().st_mode&0o777)==0o640
    else:
     target=out.read_bytes();r['outputSHA']=sha(target);r['changed']=[i for i,(x,y)in enumerate(zip(b,target))if x!=y] if len(b)==len(target) else None
     r['readback']=run(tool,'--print-rpath',out)
     if name!='be':
      r['withProviders']=guest(out,'-E','LD_LIBRARY_PATH='+str(folder))
      before=guest(out);dest.rename(case/'moved');r['guest']=[before,guest(case/'moved/program')]
    rows.append(r)
a.output.write_text(json.dumps(dict(editors={k:sha(p.read_bytes()) for k,p in ed.items()},qemu=sha(a.qemu.read_bytes()),providers={k:sha(b)for k,b in providers.items()},rows=rows),indent=2)+'\n')
for r in rows:
 if r['writer']=='candidate':print(r['source'],r['op'],r['command'][0],r['command'][2].strip(),r.get('guest',[['-']])[0][0],r.get('sentinel'))
