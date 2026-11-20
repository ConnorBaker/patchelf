"""An independent loader reads all program rows from AT_PHDR before normal startup."""
import argparse,json,struct,os,shutil,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('edited','probe','qemu','sysroot','out'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();a.out.mkdir();result={}
for path in sorted(a.edited.glob('*.out')):
 b=path.read_bytes()
 if b==b'sentinel':continue
 ph=struct.unpack_from('<Q',b,32)[0];n=struct.unpack_from('<H',b,56)[0]
 rows=[struct.unpack_from('<IIQQQQQQ',b,ph+i*56) for i in range(n)]
 p=next(r for r in rows if r[0]==3);name=b[p[2]:p[2]+p[5]].split(b'\0')[0]
 d=a.out/path.stem;d.mkdir();assert name.startswith(b'./');shutil.copy2(a.probe,os.fsencode(d)+b'/'+name[2:])
 run=subprocess.run([a.qemu,'-L',a.sysroot,path],cwd=d,capture_output=True,check=True)
 addr,width,count=struct.unpack_from('<QQQ',run.stdout)
 got=run.stdout[24:24+width*count];assert len(got)==width*count==56*n and got==b[ph:ph+56*n]
 result[path.stem]=dict(file=ph,rows=n,bytes=len(got),auxv=hex(addr),complete=True)
print(json.dumps(result,indent=2))
