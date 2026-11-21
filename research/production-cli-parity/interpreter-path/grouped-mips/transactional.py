from pathlib import Path
import hashlib,json,os,struct,subprocess,sys
z=Path(sys.argv[1]).resolve();base=z/'mips';ip='/packages/relocated/toolchain/lib/ld.so.1'
orig=base.read_bytes();buf=bytearray(orig);sh=struct.unpack_from('<I',buf,32)[0];ss,sn,idx=struct.unpack_from('<HHH',buf,46)
at=struct.unpack_from('<I',buf,sh+idx*ss+16)[0];i=buf.index(b'.dynstr\0',at);buf[i+1]=ord('x');src=z/'missing-dynstr';src.write_bytes(buf);src.chmod(0o755)
def run(tool,file,args,out,name):
 old=file.read_bytes()
 if out:
  if out.exists():out.unlink()
  if name=='existing':out.write_bytes(b'untouched');out.chmod(0o751)
 cmd=[tool,*args]+(['--output',out] if out else [])+[file]
 p=subprocess.run(cmd,capture_output=True);return dict(rc=p.returncode,stderr=p.stderr.decode(),originalUnmodified=file.read_bytes()==old,exists=out.exists() if out else None,sentinelAndMode=(out.exists() and out.read_bytes()==b'untouched' and out.stat().st_mode&0o777==0o751) if out else None)
I=['--set-interpreter',ip];P=['--force-rpath','--set-rpath','$ORIGIN/lib'];r={}
for k,t in [('old',z/'oldcmd'),('trial',z/'command'),('cpp',Path(sys.argv[2]))]:
 cases={}
 for n,s,flags,out,which in [('first',src,I,z/(k+'-intermediate'),'absent'),('group-missing',src,I+P,z/(k+'-missing'),'absent'),('group-retained',src,I+P,z/(k+'-sentinel'),'existing'),('inplace',src,I+P,None,None)]:
  cases[n]=run(t,s,flags,out,which)
 mid=z/(k+'-intermediate')
 if mid.exists():cases['second']=run(t,mid,P,z/(k+'-second'),'absent')
 r[k]=cases
count=z/'counted';count.write_bytes(ip.encode()+b'\0\xfftrailing')
dst=z/'counted.out';r['counted']=run(z/'command',base,['--set-interpreter','@'+str(count),*P],dst,'absent')
if dst.exists():
 b=dst.read_bytes();p=struct.unpack_from('<I',b,28)[0];n=struct.unpack_from('<H',b,44)[0]
 x=next(row for j in range(n) if (row:=struct.unpack_from('<8I',b,p+32*j))[0]==3)
 r['counted']['raw']=b[x[1]:x[1]+x[4]].hex();assert b[x[1]:x[1]+x[4]]==count.read_bytes()+b'\0'
(z/'rollback.json').write_text(json.dumps(r,indent=2)+'\n')
