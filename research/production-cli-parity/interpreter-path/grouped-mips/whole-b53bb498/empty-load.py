"""Compare an empty incongruent mapping and the one-byte memory counter on the same setters."""
import argparse,hashlib,json,struct,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for n in ['fixture','prior','candidate','cpp','out']:p.add_argument(n,type=Path)
a=p.parse_args();original=a.fixture.read_bytes()
def sha(b):return hashlib.sha256(b).hexdigest()
def headers(b):
 start=struct.unpack_from('<Q',b,32)[0];step,n=struct.unpack_from('<HH',b,54)
 return [(start+i*step,struct.unpack_from('<II6Q',b,start+i*step)) for i in range(n)]
pos,= [off for off,r in headers(original) if r[0]==1 and r[5]==r[6]==0]
active=bytearray(original);struct.pack_into('<Q',active,pos+40,1)
r={}
with tempfile.TemporaryDirectory() as td:
 d=Path(td)
 for n,b in [('empty',original),('active',active)]:
  s=d/'source';s.write_bytes(b)
  r[n]=dict(input=sha(b),loads=[v for _,v in headers(b) if v[0]==1],cases={})
  for arg in ['/tmp/ld.so','ld-linux-x86-64.so.2']:
   for label,exe in [('prior',a.prior),('candidate',a.candidate),('cpp',a.cpp)]:
    o=d/'out';o.write_bytes(b'sentinel');o.chmod(0o640)
    q=subprocess.run([exe,'--set-interpreter',arg,'--output',o,s],capture_output=True)
    z=o.read_bytes();assert s.read_bytes()==b
    rr=dict(status=q.returncode,diagnostic=q.stderr.decode(),sentinel=(z==b'sentinel' and o.stat().st_mode&511==0o640))
    if q.returncode==0:
     curr=headers(z);ip,=[x for _,x in curr if x[0]==3];rr.update(output=sha(z),kernel=z[ip[2]:ip[2]+ip[5]].split(b'\0')[0].decode(),otherProgramsAgree=([v for _,v in curr if v[0]!=3]==[v for _,v in headers(b) if v[0]!=3]))
    r[n]['cases'][arg+' '+label]=rr
a.out.write_text(json.dumps(r,indent=2)+'\n')
