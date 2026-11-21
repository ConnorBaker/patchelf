import argparse,hashlib,json,os,struct,subprocess,gzip,shutil,sys
from pathlib import Path
ap=argparse.ArgumentParser()
ap.add_argument('d',type=Path);ap.add_argument('repo',type=Path);ap.add_argument('cpp',type=Path)
cfg=ap.parse_args();d=cfg.d.resolve();repo=cfg.repo;arg='/packages/relocated/toolchain/lib/ld.so.1';lib=d/'package/lib';lib.mkdir(parents=True,exist_ok=True)
root=d/'root';(root/'lib').mkdir(parents=True,exist_ok=True)
for n in ['ld.so.1','libc.so.6']:
 f=root/'lib'/n
 if not f.exists():f.symlink_to(d/'tools/cross-mips/prefix/usr/mipsel-linux-gnu/lib'/n)
loader=root/arg[1:];loader.parent.mkdir(parents=True,exist_ok=True)
if not loader.exists():loader.symlink_to((root/'lib/ld.so.1').resolve())
pre='471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'
for n in ['libfoo','libbar']:(lib/(n+'.so')).write_bytes(gzip.decompress(subprocess.check_output(['git','-C',repo,'show',pre+n+'.gz'])))
def sha(b):return hashlib.sha256(b).hexdigest()
def headers(b):
 ph,sh=struct.unpack_from('<II',b,28);ps,pn,ss,sn,ni=struct.unpack_from('<5H',b,42)
 p=[struct.unpack_from('<8I',b,ph+i*ps) for i in range(pn)];s=[struct.unpack_from('<10I',b,sh+i*ss) for i in range(sn)]
 tab=s[ni];nt=b[tab[4]:tab[4]+tab[5]]
 sections={nt[r[0]:].split(b'\0',1)[0].decode():r for r in s};return p,sections
def observe(b):
 p,s=headers(b);ip=next(r for r in p if r[0]==3);pool=s['.dynstr'];named=s['.interp']
 def cstr(pos):return b[pos:].split(b'\0',1)[0].decode()
 dp=s['.dynamic'];ds=next(r for r in p if r[0]==2)
 def refs(off):
  rows=[]
  for i in range(512):
   t,v=struct.unpack_from('<II',b,off+8*i)
   if t==0:break
   rows.append((t,v))
  ptr=next(v for t,v in rows if t==5)
  a=next(r[1]+ptr-r[2] for r in p if r[0]==1 and r[2]<=ptr<r[2]+r[4])
  return [[t,v,cstr(a+v)] for t,v in rows if t in [1,14,15,29]]
 return dict(kernel=cstr(ip[1]),section=cstr(named[4]),raw=b[ip[1]:ip[1]+ip[4]].hex(),interp=[ip[1],ip[2],ip[4]],pool=[pool[4],pool[3],pool[5]],sectionRefs=refs(dp[4]),runtimeRefs=refs(ds[1]),sha=sha(b))
def run(bin,src,args,dst):
 b=src.read_bytes();dst.write_bytes(b'ORIGINAL DESTINATION');dst.chmod(0o750)
 x=subprocess.run([bin,*args,'--output',dst,src],capture_output=True)
 assert src.read_bytes()==b
 res=dict(status=x.returncode,diagnostic=x.stderr.decode(),destMode=oct(dst.stat().st_mode&0o777))
 if x.returncode==0:res['output']=observe(dst.read_bytes())
 else:res['untouched']=dst.read_bytes()==b'ORIGINAL DESTINATION' and res['destMode']=='0o750'
 return res
def guest(file):
 def invoke(f):return subprocess.run([d/'tools/usr/bin/qemu-mipsel-static','-L',root,f],capture_output=True).returncode
 a=invoke(file);pack=file.parent;m=d/'relocated-package';pack.rename(m)
 try:b=invoke(m/file.name)
 finally:m.rename(pack)
 loader.unlink()
 try:c=invoke(file)
 finally:loader.symlink_to((root/'lib/ld.so.1').resolve())
 return [a,b,c]
S=d/'mips';orig=S.read_bytes();p,s=headers(orig);pool=s['.dynstr'];at=struct.unpack_from('<I',orig,28)[0]+10*32
out={}
for case,off,ref in [('plain',None,None),('watched-old',pool[4]+205,'change'),('watched-equal',pool[4]+216,'retain')]:
 src=d/(case+'.src');b=bytearray(orig)
 if off is not None:
  # Retained ordinary PT_LOOS payload at an elected path byte or its unchanged terminator.
  if case=='watched-equal':off=pool[4]+217
  struct.pack_into('<8I',b,at,0x60004567,off,0x400000+off,0x400000+off,1,1,4,1)
 src.write_bytes(b);src.chmod(0o755)
 for label,bin in [('trial',d/'command'),('upstream',cfg.cpp)]:
  for path in (['$ORIGIN/lib','$ORIGIN/./lib'] if case=='plain' else ['$ORIGIN/lib']):
   ip=['--set-interpreter',arg];sp=['--force-rpath','--set-rpath',path]
   casekey=case+'/'+label+'/'+path;pack=lib.parent
   o={'source':observe(b),'steps':{}};out[casekey]=o
   for name,steps in [('IP',[ip,sp]),('PI',[sp,ip]),('group',[ip+sp]),('argvReversed',[sp+ip])]:
    q=src;rs=[];o['steps'][name]=rs
    for i,args in enumerate(steps):
     dst=pack/(name+str(i));r=run(bin,q,args,dst);rs.append(r)
     if r['status']:break
     q=dst
    if not rs[-1]['status']:rs[-1]['guest']=guest(q)
   print(casekey,[(k,v[-1]['status'],v[-1].get('guest')) for k,v in o['steps'].items()],flush=True)
(d/'controls.json').write_text(json.dumps(out,indent=2)+'\n')
