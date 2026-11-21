"""Compare both real constructors against their previous outputs on shared and competing indices."""
import hashlib, json, os, struct, subprocess as sp, sys, tempfile
from pathlib import Path
sdk, previous, shared, lower, fixtures = map(Path,sys.argv[1:])
sys.dont_write_bytecode=True
sys.path.insert(0,str(fixtures))
from fixtures import fixtures as generate
def run(prefix, mode, source, text, output):
    env=os.environ|{'LEAN_PATH':str(prefix)+':'+str(lower)}
    output.write_bytes(b'existing')
    result=sp.run([sdk/'lean','--run',prefix/(mode+'.lean'),source,text,output],
                  cwd=prefix,env=env,capture_output=True)
    return result.returncode,result.stdout,result.stderr,output.read_bytes()
with tempfile.TemporaryDirectory() as td:
    d=Path(td);generate(d); result=[]
    # Both numeric indices spell Z. Current 328 must win over smaller 73 on both original contracts.
    same=bytearray((d/'valid').read_bytes());struct.pack_into('<Q',same,64944,328)
    struct.pack_into('<Q',same,64936,29);(d/'same').write_bytes(same)
    for source in ['valid','partial','split','same']:
        for mode in ['TagApply','Apply']:
            first=run(previous,mode,d/source,'Z',d/'before')
            then=run(shared,mode,d/source,'Z',d/'after')
            assert first==then,(source,mode,first[:3],then[:3])
            status,_,err,out=then
            if mode=='TagApply' and source!='same':
                assert status==1 and out==b'existing'
                value=None
            else:
                expected=328 if source in ('same','partial') else 73
                value,=struct.unpack_from('<Q',out,64944)
                assert status==0 and value==expected
                if source=='same':
                    assert [i for i,(a,b) in enumerate(zip(same,out)) if a!=b]==[64936]
            result.append([source,mode,status,value,err.decode().strip(),hashlib.sha256(out).hexdigest()])
    print(json.dumps(result,indent=2))
