"""Exercise alternate native PLT backing plus overlap and malformed controls."""
from pathlib import Path
import hashlib,json,subprocess,struct,sys,os
tool,fixture,out=map(Path,sys.argv[1:]);out.mkdir()
base=fixture.read_bytes();w=lambda d,o:struct.unpack_from('<Q',d,o)[0]
digest=lambda x:hashlib.sha256(x).hexdigest()
def read(b):
    ph=w(b,32); n=struct.unpack_from('<H',b,56)[0]
    segs=[struct.unpack_from('<II6Q',b,ph+i*56) for i in range(n)]
    dyn=next(x for x in segs if x[0]==2)
    slots={}
    for j in range(dyn[2],dyn[2]+dyn[5],16):
        tag=w(b,j)
        if not tag: break
        slots[tag]=j+8
    addr=w(b,slots[23]); size=w(b,slots[2]); sel=[x for x in segs if x[0]==1 and x[3]<=addr and addr+size<=x[3]+min(x[5],x[6])]
    data=bytes(b[sel[0][2]+addr-sel[0][3]:sel[0][2]+addr-sel[0][3]+size]) if len(sel)==1 else None
    return dyn,slots,addr,size,data
rows={}
for name in ('ordinary','overlap','unmapped','partial','null-size'):
    b=bytearray(base); dyn,slots,addr,size,_=read(b)
    if name=='overlap':
        struct.pack_into('<Q',b,slots[23],dyn[3]+slots[5]-8-dyn[2])
    elif name=='unmapped':struct.pack_into('<Q',b,slots[23],0x300000)
    elif name=='partial':struct.pack_into('<Q',b,slots[2],size-1)
    elif name=='null-size':struct.pack_into('<Q',b,slots[2],0)
    src=out/(name+'.source'); dst=out/(name+'.result');src.write_bytes(b);src.chmod(0o755);dst.write_bytes(b'sentinel')
    row=read(b)[4]
    r=subprocess.run([tool,'--set-rpath','/'+'z'*6000,'--output',dst,src],capture_output=True)
    expected=name in ('ordinary','null-size')
    assert bool(r.returncode==0)==expected,(name,r.returncode,r.stderr)
    assert src.read_bytes()==b and (expected or dst.read_bytes()==b'sentinel')
    if expected: assert read(dst.read_bytes())[4]==row
    rows[name]=dict(source=digest(b),target=digest(dst.read_bytes()),rc=r.returncode,stderr=r.stderr.decode().strip(),sameRecords=expected)
print(json.dumps(rows,indent=2))
