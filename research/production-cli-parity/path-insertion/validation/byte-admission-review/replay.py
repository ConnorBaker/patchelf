"""Compare the certified artifact and real process argv for three distinguishable operands."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
p=argparse.ArgumentParser(description=__doc__)
for k in ('lean','imports','production','binary','apt','true','out'):
    p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
env={k:os.environ[k] for k in ('PATH','HOME') if k in os.environ}
env['LEAN_PATH']=':'.join(map(str,[a.imports,a.production/'.lake/build/lib/lean',a.production/'.lake/packages/Cli/.lake/build/lib/lean']))
test=Path(__file__).resolve().with_name('Review.lean')
def sha(b):return hashlib.sha256(b).hexdigest()
def run(cmd,cwd,ok=True,extra=None):
    r=subprocess.run(cmd,cwd=cwd,env=env | (extra or {}),text=False,capture_output=True,timeout=60)
    assert (r.returncode==0)==ok and b'warning:' not in r.stdout+r.stderr,(cmd,r)
    return (r.stdout if ok else r.stdout+r.stderr).decode().strip()
def target(b):
    assert b[:6]==b'\x7fELF\x02\x01'
    ph,sh=struct.unpack_from('<2Q',b,32)
    pn=struct.unpack_from('<H',b,56)[0];sn=struct.unpack_from('<H',b,60)[0]
    pd,=[ph+i*56 for i in range(pn) if struct.unpack_from('<I',b,ph+i*56)[0]==2]
    sd,=[sh+i*64 for i in range(sn) if struct.unpack_from('<I',b,sh+i*64+4)[0]==6]
    off=struct.unpack_from('<Q',b,pd+8)[0];cap=struct.unpack_from('<Q',b,pd+32)[0]
    stop=next(i for i in range(0,cap,16) if struct.unpack_from('<Q',b,off+i)[0]==0)
    return pd,sd,stop+16,cap
def qualifier(src,case,out,ok):
    return run([a.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000',test],a.out,ok,dict(REVIEW_SOURCE=str(src),REVIEW_CASE=case,REVIEW_OUT=str(out)))
cases={'invalid':b'z\xff','genuine':'z�'.encode(),'literal':b'$ORIGIN/lib'}
result={'binary':sha(a.binary.read_bytes()),'sources':{}}
for label,src in [('true',a.true),('apt',a.apt)]:
    b=src.read_bytes();inputs=a.out/label;inputs.mkdir()
    file=inputs/'input.elf';file.write_bytes(b)
    results={'src':sha(b),'requests':[]};result['sources'][label]=results
    for name,raw in cases.items():
        cert=inputs/(name+'.cert')
        refs=qualifier(file,name,cert,True)
        out=inputs/(name+'.cli')
        run([a.binary,b'--set-rpath',raw,b'--output',out,b'input.elf'],inputs)
        assert cert.read_bytes()==out.read_bytes()
        results['requests'].append(dict(operand=raw.hex(),out=sha(out.read_bytes()),validation_and_views=refs))
    assert len({x['out'] for x in results['requests']})==3
    sentinel=inputs/'sentinel';sentinel.write_bytes(b'preserve')
    rejected=qualifier(file,'nul',sentinel,False)
    assert 'NUL in request' in rejected and sentinel.read_bytes()==b'preserve'
    assert file.read_bytes()==b
    results['nul_refusal']=rejected
    pd,sd,tight,cap=target(b)
    assert tight+16<=cap
    variant=bytearray(b)
    for coord in [pd+32,pd+40,sd+32]:
        assert struct.unpack_from('<Q',b,coord)[0]==cap
        struct.pack_into('<Q',variant,coord,tight)
    v=inputs/'no-spare.elf';v.write_bytes(variant)
    why=qualifier(v,'invalid',sentinel,False)
    assert sentinel.read_bytes()==b'preserve'
    out=inputs/'fallback.cli'
    run([a.binary,b'--set-rpath',cases['invalid'],b'--output',out,v],inputs)
    assert subprocess.check_output([a.binary,'--print-rpath',out],env=env)==cases['invalid']+b'\n'
    results['no_spare']=dict(source=sha(variant),original_size=cap,tight_size=tight,refusal=why,actual_cli=sha(out.read_bytes()))
(a.out/'results.json').write_text(json.dumps(result,indent=2)+'\n')
