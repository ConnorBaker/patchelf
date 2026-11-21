"""Compare a real retained OS program payload on the eight zero bytes."""
import hashlib,json,os,struct,subprocess
from pathlib import Path
from prepare import word,put
b=bytearray(Path('watch').read_bytes())
ph=word(b,28);ps,pn=struct.unpack_from('<HH',b,42)
p,=[ph+i*ps for i in range(pn) if word(b,ph+i*ps)==0x6474e551]
put(b,p,0x60000042)
Path('oswatch').write_bytes(b)
s=word(b,32);ss,sn=struct.unpack_from('<HH',b,46)
h,=[s+i*ss for i in range(sn) if word(b,s+i*ss+4)==6]
d,=[ph+i*ps for i in range(pn) if word(b,ph+i*ps)==2]
for c in (d+16,d+20,h+20):put(b,c,208)
Path('oswatchwide').write_bytes(b)
obs={}
for name,tool in [('oswatch',['lean','--run','MainTrial.lean']),('oswatchwide',[os.environ['PRIOR']])]:
    dest=Path(name+'.out');dest.write_bytes(b'sentinel');dest.chmod(0o755)
    proc=subprocess.run(tool+['--set-os-abi','linux','--set-rpath','$ORIGIN/libs','--output',str(dest),name],capture_output=True,text=True)
    a={'exit':proc.returncode,'stderr':proc.stderr.strip(),'output':hashlib.sha256(dest.read_bytes()).hexdigest()}
    if not proc.returncode:
        out=dest.read_bytes();ph=word(out,28)
        p,=[ph+i*ps for i in range(pn) if word(out,ph+i*ps)==0x60000042]
        o,n=word(out,p+4),word(out,p+16)
        a['emitted_watcher']=[o,n,out[o:o+n].hex()]
        assert n==8 and out[o:o+n]==bytes(8)
    obs[name]=a
print(json.dumps(obs,indent=2,sort_keys=True))
