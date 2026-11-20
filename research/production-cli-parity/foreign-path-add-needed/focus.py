import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

p=argparse.ArgumentParser()
for key in ['editor','lean','packages','guest','client390','clientarm','out']:
    p.add_argument('--'+key,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
path='$ORIGIN/providers'
lib='libnix-probe.so'
sentinel=b'untouched destination'
def run(args):
    r=subprocess.run(args,capture_output=True,timeout=90)
    return [r.returncode,r.stdout.decode(errors='replace'),r.stderr.decode(errors='replace')]
def sha(b):return hashlib.sha256(b).hexdigest()
def rows(data):
    fmt='<' if data[5]==1 else '>'
    wide=data[4]==2
    scalar=fmt+('Q' if wide else 'I')
    start=struct.unpack_from(scalar,data,32 if wide else 28)[0]
    step,n=struct.unpack_from(fmt+'HH',data,54 if wide else 42)
    ptr=next(start+step*i for i in range(n) if struct.unpack_from(fmt+'I',data,start+i*step)[0]==2)
    ofs=struct.unpack_from(scalar,data,ptr+(8 if wide else 4))[0]
    size=struct.unpack_from(scalar,data,ptr+(32 if wide else 16))[0]
    stride=16 if wide else 8
    return [(p,*struct.unpack_from(fmt+('QQ' if wide else 'II'),data,p)) for p in range(ofs,ofs+size,stride)],scalar
def meanings(bin):
    import re
    r=run(['readelf','-Wd',bin]); assert r[0]==0
    return re.findall(r'\((NEEDED|RUNPATH|RPATH|SONAME)\).*?\[([^\]]*)\]',r[1])
all_cases=[]
for arch,triple,ld,client in [('armhf','arm-linux-gnueabihf','ld-linux-armhf.so.3',a.clientarm),
                              ('s390x','s390x-linux-gnu','ld64.so.1',a.client390)]:
    src=a.packages/arch/'usr/lib'/triple/'libz.so.1.3.1'
    data=src.read_bytes()
    template,scalar=rows(data)
    for kind in ('normal','nameless','one-spare','no-spare'):
        d=a.out/(arch+'-'+kind);d.mkdir()
        original=d/'source'
        b=bytearray(data)
        if kind=='nameless':
            pos,_,_=next(x for x in template if x[1]==14)
            struct.pack_into(scalar,b,pos,0x6000ddca)
        if kind in ('one-spare','no-spare'):
            room=2 if kind=='one-spare' else 1
            zero=[p for p,t,_ in template if not t]
            assert len(zero)>room
            for pos in zero[:-room]:
                struct.pack_into(scalar,b,pos,0x6000ddca)
        original.write_bytes(b); initial=sha(b)
        g=a.guest/arch/'usr/lib'/triple
        providers=d/'providers';providers.mkdir()
        alias=providers/lib;alias.symlink_to(g/'libm.so.6')
        middle=d/'middle'
        first=run([a.lean,'--run',Path(__file__).parent/'Stage.lean',original,path,lib,middle])
        dest=d/'libz.so.1';dest.write_bytes(sentinel)
        op=run([a.editor,'--set-rpath',path,'--add-needed',lib,'--output',dest,original])
        rec=dict(arch=arch,kind=kind,source=initial,original=meanings(original),stage=first[0],
                 command=op,sentinel=dest.read_bytes()==sentinel)
        if first[0]==0:
            rec['middle']=meanings(middle)
            assert ('RUNPATH',path) in rec['middle'] and ('NEEDED',lib) not in rec['middle']
            assert lib.encode()+b'\0' in middle.read_bytes()
        if kind in ('normal','nameless'):
            assert op[0]==0, rec
            obs=meanings(dest);rec['target']=obs;rec['file']=sha(dest.read_bytes())
            assert obs==[('NEEDED',lib)]+rec['middle']
            if kind=='nameless':assert all(k!='SONAME' for k,_ in obs)
            q=a.guest/'usr/bin'/('qemu-'+('arm' if arch=='armhf' else 's390x')+'-static')
            guest=[q,g/ld,'--inhibit-cache','--library-path',str(d)+':'+str(g)]
            cmd=guest+([client,dest,'libz.so.1'] if arch=='armhf' else [client])
            active=run(cmd);rec['guest']=active
            # ARM also queries the already loaded object by its basename.
            if arch=='s390x':assert active[0]==0,rec
            else:assert active[0]==0 and '1.3.1' in active[1],rec
            alias.unlink();missing=run(cmd);rec['missing']=missing
            assert missing[0]!=0,rec
        else:
            assert op[0]!=0 and rec['sentinel'],rec
            assert first[0]==(0 if kind=='one-spare' else 1),rec
        assert sha(original.read_bytes())==initial
        all_cases.append(rec)
(a.out/'focus.json').write_text(json.dumps(all_cases,indent=2)+'\n')
