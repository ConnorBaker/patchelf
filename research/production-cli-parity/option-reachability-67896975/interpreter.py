"""Reopen both PT_INTERP and the ordinary setters; exercise the staged MIPS installation."""
import argparse,gzip,hashlib,json,os,shutil,struct,subprocess,tempfile
from pathlib import Path
def sha(b): return hashlib.sha256(b).hexdigest()
def text(cmd,*args,env=None):
 p=subprocess.run([cmd,*args],capture_output=True,env=env)
 return [p.returncode,p.stdout.decode(errors='replace'),p.stderr.decode(errors='replace')]
def read_interp(b):
 order='<' if b[5]==1 else '>';wide=b[4]==2
 off=struct.unpack_from(order+('Q' if wide else 'I'),b,32 if wide else 28)[0]
 sz,n=struct.unpack_from(order+'HH',b,54 if wide else 42)
 for i in range(n):
  fields=struct.unpack_from(order+('IIQQQQQQ' if wide else 'IIIIIIII'),b,off+i*sz)
  if fields[0]==3:
   a,k=(fields[2],fields[5]) if wide else (fields[1],fields[4]);return b[a:a+k].split(b'\0')[0].decode()
def members(repo,commit,name):return subprocess.check_output(['git','-C',repo,'show',commit+':'+name])
P=argparse.ArgumentParser();[P.add_argument(k,type=Path) for k in ['repo','candidate','cpp','qemu','sysroot','out']]
a=P.parse_args(); pin='2b4b49d36b62690860414dd127f567be4f1f3208'
wanted='/packages/relocated/toolchain/lib/ld.so.1'
prefix='research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'
with tempfile.TemporaryDirectory() as clean:
 tmp=Path(clean); root=tmp/'root';install=tmp/'package';(install/'lib').mkdir(parents=True)
 (root/'lib').mkdir(parents=True)
 loader=a.sysroot/'lib/ld.so.1'
 alias=root/wanted[1:];alias.parent.mkdir(parents=True);alias.symlink_to(loader.resolve())
 for name in ['ld.so.1','libc.so.6']:(root/'lib'/name).symlink_to((a.sysroot/'lib'/name).resolve())
 sources={'package-mipsel':gzip.decompress(members(a.repo,'471decca',prefix+'source.gz'))}
 for k in ['libfoo','libbar']:(install/'lib'/(k+'.so')).write_bytes(gzip.decompress(members(a.repo,'471decca',prefix+k+'.gz')))
 for arch in ['i386','armhf','s390','amd64']:
  sources[arch]=members(a.repo,pin,'tests/no-rpath-prebuild/no-rpath-'+arch)
 out=[]
 for name,b in sources.items():
  ip=read_interp(b);src=install/name;src.write_bytes(b);src.chmod(0o755)
  if ip is None:
   out.append(dict(source=name,sha=sha(b),skip='no PT_INTERP'));continue
  for op,flags in [('identity',['--set-interpreter',ip]),('changed',['--set-interpreter',wanted]),('grouped',['--set-interpreter',wanted,'--force-rpath','--set-rpath','$ORIGIN/lib'])]:
   for label,bin_ in [('lean',a.candidate),('cpp',a.cpp)]:
    dst=install/'program';r=text(bin_,*flags,'--output',dst,src)
    row=dict(source=name,inputSHA=sha(b),before=ip,op=op,flags=flags,editor=label,result=r,unchangedInput=(src.read_bytes()==b))
    if dst.exists():
     o=dst.read_bytes();row.update(outputSHA=sha(o),kernel=read_interp(o))
     if name=='package-mipsel':
      extra=['-E','LD_LIBRARY_PATH='+str(install/'lib')] if op!='grouped' else []
      row['guest']=text(a.qemu,'-L',root,*extra,dst)
      install.rename(tmp/'moved')
      movedextra=['-E','LD_LIBRARY_PATH='+str(tmp/'moved/lib')] if op!='grouped' else []
      row['moved']=text(a.qemu,'-L',root,*movedextra,tmp/'moved/program')
      (tmp/'moved').rename(install)
     dst.unlink()
    else:
     dst.write_bytes(b'sentinel');dst.chmod(0o640);again=text(bin_,*flags,'--output',dst,src)
     row['preservedExisting']=again==r and dst.read_bytes()==b'sentinel' and dst.stat().st_mode&0o777==0o640;dst.unlink()
    out.append(row)
 a.out.write_text(json.dumps(dict(upstream=pin,hashes={k:sha(p.read_bytes()) for k,p in [('lean',a.candidate),('cpp',a.cpp),('qemu',a.qemu),('loader',loader)]},rows=out),indent=2)+'\n')
