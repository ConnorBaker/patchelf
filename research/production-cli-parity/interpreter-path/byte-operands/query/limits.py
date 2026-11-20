"""Separate the Linux PT_INTERP extent bound from the first pathname length."""
import argparse,json,os,shutil,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
for key in ('editor','source','loader','out'):p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args();a.out.mkdir();d=a.out.resolve();shutil.copy2(a.loader,d/'z')
def call(*args):
    try:
        r=subprocess.run(args,cwd=d,capture_output=True)
        return dict(rc=r.returncode,stdout=r.stdout.hex(),stderr=r.stderr.hex())
    except OSError as err:return dict(errno=err.errno)
def extent(path):
    b=path.read_bytes();ph=struct.unpack_from('<Q',b,32)[0];pn=struct.unpack_from('<H',b,56)[0]
    p=next(k for k in range(ph,ph+pn*56,56) if struct.unpack_from('<I',b,k)[0]==3)
    return struct.unpack_from('<Q',b,p+32)[0]
rows={}
for n in (2,4095,4096,4097):
    raw=(b'z\0'+b'p'*n)[:n-1];arg=d/str(n);arg.write_bytes(raw)
    out=d/f'out-{n}';out.write_bytes(b'sentinel')
    r=call(a.editor,'--set-interpreter','@'+str(arg),'--output',out,a.source)
    row=dict(edit=r,untouched=out.read_bytes()==b'sentinel')
    if r['rc']==0:out.chmod(0o755);row.update(extent=extent(out),process=call(out))
    rows[n]=row
print(json.dumps(rows,indent=2))
