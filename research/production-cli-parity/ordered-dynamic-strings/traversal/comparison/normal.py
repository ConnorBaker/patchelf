import argparse,hashlib,json,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('original','staged','fused','apt','installed','arm','s390','work'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.work.mkdir()
tools=[a.original,a.staged,a.fused]
cases=[('apt-stored',a.apt,['--set-rpath','libc.so.6']),('apt-allocate',a.apt,['--set-rpath','$ORIGIN/../lib/pkgs']),('installed-typed',a.installed,['--set-rpath','$ORIGIN/../lib/pkgs']),('arm-empty',a.arm,['--set-soname','']),('s390-stored',a.s390,['--set-soname','libc.so.6'])]
src=a.apt.read_bytes()
ph,=struct.unpack_from('<Q',src,32);stride,n=struct.unpack_from('<HH',src,54)
ds,=[r for r in (struct.unpack_from('<IIQQQQQQ',src,ph+i*stride) for i in range(n)) if r[0]==2]
rows=[(pos,*struct.unpack_from('<QQ',src,pos)) for pos in range(ds[2],ds[2]+ds[5],16)]
end,= [v for off,t,v in rows if t==10]
debug,=[off for off,t,v in rows if t==21]
needed=[off for off,t,v in rows if t==1]
for label,off,tag in [('ignored-bad',debug,21),('first-bad',needed[0],1),('later-bad',needed[-1],1),('hidden-by-path',needed[0],29)]:
 b=bytearray(src);struct.pack_into('<QQ',b,off,tag,end);f=a.work/label;f.write_bytes(b)
 cases.append((label,f,['--set-rpath','libc.so.6']))
result={}
for label,src,args in cases:
 dest=a.work/(label+'.out')
 def run(tool):
  dest.write_bytes(b'ORIGINAL-DESTINATION')
  proc=subprocess.run([tool,*args,'--output',str(dest),str(src)],capture_output=True)
  return [proc.returncode,proc.stdout.decode(),proc.stderr.decode(),hashlib.sha256(dest.read_bytes()).hexdigest()]
 rs=[run(tool) for tool in tools]
 assert rs.count(rs[0])==3,(label,rs)
 result[label]=rs[0]
print(json.dumps(result,indent=2))
