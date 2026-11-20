"""Distinguish the final legacy request check from an earlier section-owned conflict."""
import argparse,hashlib,json,struct,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('old','new','fixture'):p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args()
s=a.fixture.read_bytes()
def oldrows(b):
    off=struct.unpack_from('<Q',b,32)[0];w,n=struct.unpack_from('<HH',b,54)
    return [(off+i*w,struct.unpack_from('<IIQQQQQQ',b,off+i*w)) for i in range(n)]
def section(b,kind):
    o=struct.unpack_from('<Q',b,40)[0];w,n,shstr=struct.unpack_from('<HHH',b,58)
    rs=[struct.unpack_from('<IIQQQQIIQQ',b,o+w*i) for i in range(n)]
    names=rs[shstr][4]
    return next(r for r in rs if b[names+r[0]:].split(b'\0',1)[0]==kind)
def H(b):return hashlib.sha256(b).hexdigest()
pool=section(s,b'.dynstr');ver=section(s,b'.gnu.version_r')
eh,r=next((o,r) for o,r in oldrows(s) if r[0]==0x6474e550)
assert pool[3]==pool[4] and ver[3]==ver[4] and pool[4]+pool[5]<=ver[4]
blocks=[]
pos=ver[4]
for i in range(ver[7]):
    _,cnt,name,aux,nxt=struct.unpack_from('<HHIII',s,pos)
    if s[pool[4]+name:].split(b'\0',1)[0]==b'libalpha.so': blocks.append(pos+4)
    pos+=nxt
assert len(blocks)==1
lo=pool[4]+pool[5]-1;field=blocks[0]
out={}
with tempfile.TemporaryDirectory() as name:
 d=Path(name)
 for label,hi in [('equal-ended',field),('conflicts-with-version',field+4)]:
    b=bytearray(s)
    b[eh:eh+56]=struct.pack('<IIQQQQQQ',r[0],r[1],lo,lo,lo,hi-lo,hi-lo,4)
    src=d/'source';src.write_bytes(b);row={}
    for tool in (a.old,a.new):
        target=d/'target';target.write_bytes(b'sentinel')
        r2=subprocess.run([tool,'replace-needed','libalpha.so','alpha.so','--output',target,src],capture_output=True)
        z=target.read_bytes()
        if label=='equal-ended':assert r2.returncode==0,(r2.stderr,label)
        else:assert r2.returncode and z==b'sentinel',(r2.stderr,label)
        row[H(tool.read_bytes())]={'status':r2.returncode,'diagnostic':r2.stderr.decode().strip(),'destination':H(z)}
    out[label]={'source':H(b),'covered':[lo,hi],'vn_file':field,'tools':row}
print(json.dumps(out,indent=2))
