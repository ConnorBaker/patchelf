"""Use a genuine executable packaging bundle as a selected non-allocated section."""
import os,sys,struct,subprocess,time,json
from pathlib import Path
source,resource,out,editor=map(Path,sys.argv[1:]);out.mkdir()
b=bytearray(source.read_bytes()); ph=struct.unpack_from('<Q',b,32)[0];n=struct.unpack_from('<H',b,56)[0]
loads=[k for k in range(ph,ph+n*56,56) if struct.unpack_from('<I',b,k)[0]==1];struct.pack_into('<Q',b,loads[-1]+40,128*1024*1024)
sh=struct.unpack_from('<Q',b,40)[0];sn,si=struct.unpack_from('<HH',b,60)
names=struct.unpack_from('<Q',b,sh+si*64+24)[0]
comment=next(sh+i*64 for i in range(sn) if b[names+struct.unpack_from('<I',b,sh+i*64)[0]:].startswith(b'.comment\0'))
data=resource.read_bytes()
off=len(b);struct.pack_into('<QQ',b,comment+24,off,len(data));b.extend(data)
src=out/'bundle';src.write_bytes(b);src.chmod(0o755);goal=b'./'+b'p'*24+b'\xff'
assert len(goal)==27
records=[]
for _ in range(3):
 dest=out/'target';dest.write_bytes(b'sentinel');t=time.monotonic()
 q=subprocess.run([editor,'--set-interpreter',goal,'--output',dest,src],capture_output=True)
 records.append(dict(seconds=time.monotonic()-t,code=q.returncode,kept=dest.read_bytes()==b'sentinel',error=q.stderr.decode()))
print(json.dumps(dict(bytes=len(b),runs=records),indent=2))
