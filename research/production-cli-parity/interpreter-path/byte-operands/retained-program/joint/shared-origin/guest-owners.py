"""Elect one byte of the interpreter simultaneously as a vendor file/memory payload."""
from pathlib import Path
import argparse,json,os,struct,shutil,subprocess
p=argparse.ArgumentParser()
for key in ('source','editor','out','loader'):p.add_argument('--'+key,type=Path,required=True)
p.add_argument('--qemu',type=Path,required=True);p.add_argument('--sysroot',type=Path,required=True)
a=p.parse_args();d=a.out.resolve();d.mkdir();original=a.source.read_bytes()
ph=struct.unpack_from('<Q',original,32)[0];pn=struct.unpack_from('<H',original,56)[0]
rows=list(range(ph,ph+pn*56,56));interp=next(i for i in rows if struct.unpack_from('<I',original,i)[0]==3)
note=next(i for i in rows if struct.unpack_from('<I',original,i)[0]==4)
ot,va=struct.unpack_from('<QQ',original,interp+8);w=struct.unpack_from('<Q',original,interp+32)[0]
new=b'./'+b'p'*(w-4)+b'\xff';assert len(new)==w-1
shutil.copy2(os.fsencode(a.loader),os.fsencode(d)+b'/'+new[2:])
def run(args):
    q=subprocess.run(args,cwd=d,capture_output=True);return [q.returncode,q.stdout.hex(),q.stderr.hex()]
results={}
for label,delta in [('different',3),('equal',w-1),('adjacent',w),('extend-different',w),('extend-equal',w)]:
    b=bytearray(original);struct.pack_into('<IIQQQQQQ',b,note,0x600000fb,4,ot+delta,va+delta,va+delta,1,1,1)
    wanted=new
    if label.startswith('extend'):
        b[ot+w]=0x5a if label=='extend-different' else 0
        wanted=new+b'q'
        shutil.copy2(os.fsencode(a.loader),os.fsencode(d)+b'/'+wanted[2:])
    src=d/(label+'.src');dst=d/(label+'.out');src.write_bytes(b);src.chmod(0o755);dst.write_bytes(b'sentinel')
    before=run([a.qemu,'-L',a.sysroot,src]);edit=run([a.editor,'--set-interpreter',wanted,'--output',dst,src])
    q=dict(source=before,edit=edit,sentinel=dst.read_bytes()==b'sentinel')
    if edit[0]==0:
        dst.chmod(0o755);q['target']=run([a.qemu,'-L',a.sysroot,dst]);out=dst.read_bytes();pp=struct.unpack_from('<Q',out,32)[0];cnt=struct.unpack_from('<H',out,56)[0];ith=next(k for k in range(pp,pp+56*cnt,56) if struct.unpack_from('<I',out,k)[0]==3);q['sourceInterpOffset']=ot;q['targetInterpOffset']=struct.unpack_from('<Q',out,ith+8)[0]
    results[label]=q
print(json.dumps(results,indent=2))
