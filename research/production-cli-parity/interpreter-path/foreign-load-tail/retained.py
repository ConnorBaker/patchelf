"""Check original resources, file and mapped interpreter reads, and elected conflicting owners."""
import argparse,json,subprocess,struct,gzip,tempfile,hashlib
from pathlib import Path
P=argparse.ArgumentParser()
for k in ['repo','editor','qemu','sysroot','out']:P.add_argument('--'+k,type=Path,required=True)
a=P.parse_args();want=b'/packages/relocated/toolchain/lib/ld.so.1';sha=lambda b:hashlib.sha256(b).hexdigest()
def read(key):return subprocess.check_output(['git','-C',a.repo,'show',key])
def parse(b):
 order='<' if b[5]==1 else '>';u=lambda fmt,o:struct.unpack_from(order+fmt,b,o);assert b[4]==1
 ph,sh=u('II',28);psz,pn,ss,sn,ni=u('HHHHH',42)
 progs=[u('8I',ph+i*psz)for i in range(pn)];sects=[u('10I',sh+i*ss)for i in range(sn)]
 body=lambda s:b[s[4]:s[4]+s[5]];tab=body(sects[ni]);names=[tab[s[0]:].split(b'\0',1)[0] for s in sects]
 si=names.index(b'.interp');s=sects[si];pi=next(i for i,p in enumerate(progs)if p[0]==3);p=progs[pi]
 loads=[(i,l)for i,l in enumerate(progs)if l[0]==1]
 [li]=[i for i,l in loads if l[1]<=s[4] and s[4]+s[5]<=l[1]+l[4] and l[2]+s[4]==s[3]+l[1]]
 owner=progs[li]; cut=owner[1]+owner[4];v=owner[2]+owner[4]
 pages={}
 for pg in [4096,8192,16384,32768,65536]:
  if any(l[1]%pg!=l[2]%pg for _,l in loads):continue
  addr=p[2];end=addr+p[4];origin=None
  for _,l in loads:
   start=l[2]//pg*pg;stop=(l[2]+l[4]+pg-1)//pg*pg
   if start<=addr and end<=stop and l[4] and l[6]&4:
    origin=l[1]//pg*pg+addr-start
   if l[5]>l[4] and max(addr,l[2]+l[4])<min(end,(l[2]+l[5]+pg-1)//pg*pg): origin=None
  pages[pg]=origin
 return dict(ph=ph,pbytes=psz,pi=pi,li=li,cut=cut,virt=v,ip=p,section=s,si=si,pages=pages,programs=progs,
             readyOwner=(p[1:3]==(s[4],s[3]) and p[4]==p[5]==s[5] and p[3] in [0,p[2]] and owner[4]==owner[5] and owner[6]&6==4),dyn=body(sects[names.index(b'.dynamic')]),pool=body(sects[names.index(b'.dynstr')]))
root='471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'
mips=gzip.decompress(read(root+'source.gz'));out=[]
with tempfile.TemporaryDirectory() as t:
 d=Path(t);(d/'lib').mkdir()
 for name in ['libfoo','libbar']:(d/'lib'/(name+'.so')).write_bytes(gzip.decompress(read(root+name+'.gz')))
 sysroot=d/'root';alias=sysroot/want[1:].decode();alias.parent.mkdir(parents=True);(sysroot/'lib').mkdir()
 for n in ['ld.so.1','libc.so.6']:(sysroot/'lib'/n).symlink_to((a.sysroot/'lib'/n).resolve())
 alias.symlink_to((a.sysroot/'lib/ld.so.1').resolve())
 def run(name,src,expect=True,keep=False,arg=want,payload=None):
  x=d/(name+'.source');y=d/(name+'.out');x.write_bytes(src);x.chmod(0o755);y.write_bytes(b'sentinel');y.chmod(0o755)
  s=parse(src);cmd=[a.editor]+(['--no-clobber-old-sections'] if keep else [])+['--set-interpreter',arg,'--output',y,x]
  r=subprocess.run(cmd,capture_output=True);assert x.read_bytes()==src
  row=dict(name=name,source=sha(src),status=r.returncode,diagnostic=r.stderr.decode(),origin=s['ip'][1],owner=s['li'],cut=s['cut'],virtualTail=s['virt'],originalPairedOwner=s['readyOwner'],originalMappedOrigins=s['pages'])
  assert (r.returncode==0)==expect,(name,r)
  if not expect:
   assert y.read_bytes()==b'sentinel';row['destPreserved']=True;out.append(row);return
  b=y.read_bytes();z=parse(b);p=z['ip'];q=z['section'];expected=payload if payload is not None else want;data=expected+b'\0'
  assert p[1:3]==(q[4],q[3]) and p[4]==p[5]==q[5]==len(data)
  assert b[p[1]:p[1]+p[4]]==data and z['dyn']==s['dyn'] and z['pool']==s['pool']
  assert s['pages'].keys()<=z['pages'].keys() and all(o==p[1] and b[o:o+p[4]]==data for o in z['pages'].values()) and all(o==s['ip'][1]for o in s['pages'].values())
  old=s['ip'][1];raw=src[old:old+s['ip'][4]]
  assert b[old:old+len(raw)]==(raw if keep else bytes(len(raw)))
  row.update(output=sha(b),oldSize=len(src),size=len(b),pathOffset=p[1],pathVA=p[2],mappedOrigins=z['pages'],oldTextRetained=keep,dynamicSHA=sha(s['dyn']),poolSHA=sha(s['pool']))
  if name=='mips':
   args=[a.qemu,'-L',sysroot,'-E','LD_LIBRARY_PATH='+str(d/'lib'),y]
   guest=lambda:subprocess.run(args,capture_output=True).returncode
   assert guest()==46;alias.unlink();missing=guest();assert missing!=46;row['requestedLoaderUnavailable']=missing
   alias.symlink_to((a.sysroot/'lib/ld.so.1').resolve());assert guest()==46
  out.append(row)
 for name in ['mips','i386','armhf','s390']:run(name,mips if name=='mips' else read('2b4b49d3:tests/no-rpath-prebuild/no-rpath-'+name))
 run('keep-original',mips,keep=True)
 operand=d/'counted';counted=want+b'\0\xfftrail';operand.write_bytes(counted);run('counted',mips,arg='@'+str(operand),payload=counted)
 s=parse(mips); slot=s['ph']+s['li']*s['pbytes'];at=s['ph']+10*s['pbytes']
 for label,field,ok in [('equal-program',24,True),('changed-program',16,False)]:
  raw=bytearray(mips);struct.pack_into('<8I',raw,at,0x60004567,slot+field,0x400000+slot+field,0x400000+slot+field,4,4,4,1);run(label,raw,ok)
 for label,value in [('mapped-tail-changed',b'DATA'),('mapped-tail-equal',want[:4])]:
  raw=bytearray(mips);raw[s['cut']:s['cut']+4]=value
  struct.pack_into('<8I',raw,at,0x60004567,s['cut'],s['virt'],s['virt'],4,4,4,1)
  run(label,raw,False)
 raw=bytearray(mips);struct.pack_into('<I',raw,s['ph']+s['pi']*s['pbytes']+8,s['ip'][2]+1);run('different-runtime-address',raw,False)
a.out.write_text(json.dumps(out,indent=2)+'\n')
