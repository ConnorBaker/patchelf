"""Challenge the public NEEDED reader against the native glibc version consumer."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

parser=argparse.ArgumentParser(description=__doc__)
for k in ('lean','imports','fixture','out'):
    parser.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
a=parser.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
main=Path(__file__).resolve().parent.parent/'version-needed-aux/NeededUsefulMain.lean'
env={k:os.environ[k] for k in ('HOME','PATH') if k in os.environ}
def sha(b):return hashlib.sha256(b).hexdigest()
def cli(*args):
    r=subprocess.run([a.lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','--run',main,*args],
                     env=env|{'LEAN_PATH':str(a.imports)},capture_output=True,text=True,timeout=60)
    assert 'warning:' not in r.stdout+r.stderr,r
    return r
def obs(file):
    r=cli('read',file)
    assert r.returncode==0,r
    return ast.literal_eval(r.stdout.replace('true','True').replace('false','False'))
def native(file,world):
    file.chmod(0o755)
    r=subprocess.run([file],env=env|{'LD_LIBRARY_PATH':str(a.fixture/world),'LD_BIND_NOW':'1'},
                     cwd=a.out,capture_output=True,text=True,timeout=10)
    return r.returncode,r.stderr.replace(str(a.out)+'/','').replace(str(a.fixture)+'/','').strip()
data=(a.fixture/'original-consumer').read_bytes()
assert data[:6]==b'\x7fELF\x02\x01'
sh=struct.unpack_from('<Q',data,40)[0]
stride,n=struct.unpack_from('<HH',data,58)
ver,=[sh+stride*i for i in range(n) if struct.unpack_from('<I',data,sh+stride*i+4)[0]==0x6ffffffe]
v=struct.unpack_from('<Q',data,ver+24)[0]
nxt=struct.unpack_from('<I',data,v+12)[0]
ax=struct.unpack_from('<I',data,v+8)[0]
other=struct.unpack_from('<H',data,v+ax+6)[0]
ax2=struct.unpack_from('<I',data,v+nxt+8)[0]
baseline=(a.fixture/'original-consumer');o_ref,o_req=obs(baseline)
assert bytes(o_req[0][1][0][3])==b'V_alpha' and bytes(o_req[1][1][0][3])==b'V_beta'
results={}
for label,fields,admitted,initial_ok in [
        ('first-revision',[(v,'H',2)],False,False),
        ('second-revision',[(v+nxt,'H',2)],False,True),
        ('hidden',[(v+ax+6,'H',other|0x8000)],True,True),
        ('shared-aux',[(v+8,'I',nxt+ax2)],True,False)]:
    mutated=bytearray(data)
    for at,fmt,value in fields:struct.pack_into('<'+fmt,mutated,at,value)
    source=a.out/label;source.write_bytes(mutated)
    initial=native(source,'original')
    assert (initial[0]==0)==initial_ok,(label,initial)
    dst=a.out/(label+'.out');dst.write_bytes(b'sentinel')
    r=cli('set',source,dst,'libalpha.so','libbeta.so','libbeta.so','libalpha.so')
    assert (r.returncode==0)==admitted,(label,r)
    record=dict(source=sha(mutated),native_source=initial)
    if admitted:
        refs,req=obs(source);fresh,kept=obs(dst)
        assert refs==o_ref and req==kept
        mp={b'libalpha.so':b'libbeta.so',b'libbeta.so':b'libalpha.so'}
        assert fresh==[(role,list(mp.get(bytes(rt),bytes(rt))),list(mp.get(bytes(ln),bytes(ln)))) for role,rt,ln in refs]
        if label=='shared-aux':
            assert req[0]==req[1] and req[0][1][0][3]==list(b'V_beta')
            assert 'V_beta' in initial[1]
        else:
            assert req[0][1][0][2]==other|0x8000
        after=native(dst,'exchanged')
        assert (after[0]==0)==initial_ok and (initial_ok or 'V_beta' in after[1])
        record.update(output=sha(dst.read_bytes()),native_target=after,auxiliary=req[0][1][0][:3])
    else:
        assert dst.read_bytes()==b'sentinel' and 'invalid version auxiliary descriptor' in r.stderr
        record.update(refusal=r.stderr.strip(),destination_preserved=True)
    assert source.read_bytes()==mutated
    results[label]=record
(a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
