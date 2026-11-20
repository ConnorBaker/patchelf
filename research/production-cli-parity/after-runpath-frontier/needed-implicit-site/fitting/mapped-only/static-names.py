"""Compare mapped and section NEEDED with the ordered static symbol names on an i386 fixture."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess

def sha(b): return hashlib.sha256(b).hexdigest()
def names(b):
    x=struct.unpack_from('<16sHHIIIIIHHHHHH', b)
    sh=[struct.unpack_from('<10I',b,x[6]+i*x[11]) for i in range(x[12])]
    t,= [s for s in sh if s[1]==2]
    pool=sh[t[6]]
    def c(p): return b[p:b.index(0,p)].hex()
    return [c(pool[4]+struct.unpack_from('<I',b,off)[0]) for off in range(t[4],t[4]+t[5],t[9])]

def main():
    p=argparse.ArgumentParser()
    for n in ('cli','fixtures','out','qemu','guest'): p.add_argument('--'+n,type=Path,required=True)
    a=p.parse_args()
    a.out.mkdir()
    for d in ['a','b']: shutil.copytree(a.fixtures/d,a.out/d)
    rows={}
    for name,off in (('ordinary',None),('changed static suffix',11),('unchanged static suffix',18),('zero-length suffix',20)):
        data=bytearray((a.fixtures/'aa').read_bytes())
        if off is not None: struct.pack_into('<I',data,0x4004+7*16,off)
        src=a.out/'src'
        src.write_bytes(data); src.chmod(0o755)
        out=a.out/'dst';out.write_bytes(b'sentinel');out.chmod(0o755)
        cmd=[a.cli,'--set-rpath','$ORIGIN/b','--replace-needed','libsecond.so','libchoice.so','--output',out,src]
        r=subprocess.run(cmd,capture_output=True)
        assert bytes(data)==src.read_bytes()
        obs={'source':sha(data),'status':r.returncode,'error':r.stderr.decode().strip(),'src_static':names(data)}
        if off==11:
            assert r.returncode and out.read_bytes()==b'sentinel' and 'live static name' in obs['error']
        else:
            assert r.returncode==0,obs
            dst=out.read_bytes()
            assert names(data)==names(dst)
            t=subprocess.run([a.qemu,'-L',a.guest,out],capture_output=True)
            assert t.returncode==88,t
            for ph,st in [(0x3f54,0x1000),(0x6f54,0x5000)]:
                k,ix=struct.unpack_from('<II',dst,ph);assert k==1 and dst[st+ix:st+ix+13]==b'libchoice.so\x00'
            obs.update(target=sha(dst),guest=t.returncode,changes=[i for i,(x,y) in enumerate(zip(data,dst)) if x!=y])
        rows[name]=obs
    print(json.dumps({'binary':sha(a.cli.read_bytes()),'cases':rows},indent=2))
if __name__=='__main__': main()
