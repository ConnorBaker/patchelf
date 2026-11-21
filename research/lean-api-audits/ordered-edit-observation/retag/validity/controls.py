"""Run the published inputs and change only one non-allocating section on counterexamples."""
from pathlib import Path
import hashlib,json,struct,subprocess,sys
work,inputs=map(Path,sys.argv[1:])
keys=['distinct','same','shared','package-separate','package-shared','comment-overlap','load-align']
base=(inputs/'package-separate').read_bytes()
shoff,=struct.unpack_from('<Q',base,40)
stride,n,shnames=struct.unpack_from('<HHH',base,58)
headers=[struct.unpack_from('<IIQQQQIIQQ',base,shoff+j*stride) for j in range(n)]
names=headers[shnames][4]
comment=next(i for i,h in enumerate(headers) if base[names+h[0]:].startswith(b'.comment\x00'))
dyn=next(h for h in headers if h[1]==6)
pos=next(k for k in reversed(range(dyn[4],dyn[4]+dyn[5],16)) if struct.unpack_from('<Q',base,k)[0]==29)
fixtures={key:inputs/key for key in keys}
for kind,length in [('empty-in-word',0),('byte-in-word',1),('duplicate-dynamic',16)]:
    b=bytearray(base)
    sh=shoff+comment*stride
    struct.pack_into('<QQ',b,sh+24,pos+1,length)
    if kind=='duplicate-dynamic':
        struct.pack_into('<I',b,sh+4,6)
        struct.pack_into('<QQ',b,sh+24,dyn[4],dyn[5])
    path=work/kind
    path.write_bytes(b)
    fixtures[kind]=path
report={}
for key,path in fixtures.items():
    r=subprocess.run(['lean','-DwarningAsError=true','--run', 'Controls.lean',path,'$ORIGIN/a' if key in keys[:3] else 'old'],cwd=work,text=True,capture_output=True,check=True)
    report[key]={'input':hashlib.sha256(path.read_bytes()).hexdigest(),'result':r.stdout.strip()}
for k in keys[:5]:
    assert report[k]['result']=='support=true originalValidation=true sourceRows=true validateBytes=Except.ok ()', (k,report[k])
assert 'support=true' in report['empty-in-word']['result']
assert 'support=false' in report['byte-in-word']['result']
assert 'typesNotDistinct' in report['duplicate-dynamic']['result']
assert 'originalValidation=false' in report['comment-overlap']['result']
assert 'originalValidation=false' in report['load-align']['result']
print(json.dumps(report,indent=2))
