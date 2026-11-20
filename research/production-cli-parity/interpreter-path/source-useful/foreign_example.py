"""Set one fitting raw interpreter pathname in an i386 ELF and execute it with its existing providers."""
import argparse,hashlib,json,os,struct,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ('source','out','editor','qemu','sysroot','libraries'):p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args();out=a.out.resolve();out.mkdir()
src=a.source.resolve();b=src.read_bytes()
assert b[:6]==b'\x7fELF\x01\x01'
def interp(data):
    table=struct.unpack_from('<I',data,28)[0]; stride,n=struct.unpack_from('<HH',data,42)
    row=next(i for i in range(table,table+stride*n,stride) if struct.unpack_from('<I',data,i)[0]==3)
    off=struct.unpack_from('<I',data,row+4)[0]; size=struct.unpack_from('<I',data,row+16)[0]
    return off,data[off:off+size]
off,old=interp(b);n=len(old);new=b'./'+b'i'*(n-4)+b'\xff'
assert len(new)+1==n
link=os.fsencode(out)+b'/'+new[2:];os.symlink(os.fsencode(a.sysroot)+old.rstrip(b'\0'),link)
(out/'operand').write_bytes(new);edited=out/'edited'
r=subprocess.run([a.editor,'--set-interpreter',new,'--output',edited,src],capture_output=True,cwd=out,timeout=15)
assert not r.returncode,r.stderr
guest=lambda f:subprocess.run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(a.libraries.resolve()),f],cwd=out,capture_output=True,timeout=15)
g0,g1=guest(src),guest(edited)
assert interp(edited.read_bytes())==(off,new+b'\0') and (g0.returncode,g0.stdout)==(g1.returncode,g1.stdout) and b==src.read_bytes()
def sha(data):return hashlib.sha256(data).hexdigest()
print(json.dumps(dict(source=sha(b),editor=sha(a.editor.read_bytes()),target=sha(edited.read_bytes()),off=off,
                     requested=new.hex(),source_exit=g0.returncode,target_exit=g1.returncode,stdout=g1.stdout.decode(errors='replace')),indent=2))
