"""Build real byte-distinct ELF dependencies and check serialized cache and loader use."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

p=argparse.ArgumentParser(description=__doc__)
for k in ('candidate','oracle','loader','libc-dir','work'):
    p.add_argument('--'+k,required=True,type=Path)
p.add_argument('--candidate-accepts',action='store_true')
a=p.parse_args(); work=a.work.resolve();work.mkdir()
h=lambda s: hashlib.sha256(s).hexdigest()
def run(argv,**kw): return subprocess.run(argv,capture_output=True,**kw)
def cc(args,source):
    r=run([b'gcc',*args,b'-x',b'c',b'-'],input=source)
    assert not r.returncode,r.stderr
def get(b,fmt,pos): return struct.unpack_from('<'+fmt,b,pos)[0]
def phdrs(b):
    start=get(b,'Q',32); stride=get(b,'H',54); n=get(b,'H',56)
    return [struct.unpack_from('<IIQQQQQQ',b,start+i*stride) for i in range(n)]
def dynamic(b):
    row,=[r for r in phdrs(b) if r[0]==2]
    return [(p,*struct.unpack_from('<qQ',b,p)) for p in range(row[2],row[2]+row[5],16)]
def descriptor(b):
    rows=phdrs(b); found=[]
    for role in [r for r in rows if r[0]==4]:
        # These fixtures' serialized notes are 4-byte aligned.
        addr=role[3]; n=role[6];pos,=[r[2]+addr-r[3] for r in rows if r[0]==1 and r[3]<=addr and addr+n<=r[3]+r[5]]
        end=pos+n
        while pos+12<=end:
            namesz,descsz,typ=struct.unpack_from('<III',b,pos)
            d=pos+12+((namesz+3)//4)*4
            if typ==0x63a86cb6 and b[pos+12:pos+12+namesz]==b'NixOS\0':found.append(b[d:d+descsz])
            pos=d+((descsz+3)//4)*4
    return found
def runapp():
    r=run([a.loader,'--inhibit-cache','--library-path',a.libc_dir,work/'app'],env={'LD_DEBUG':'libs','LC_ALL':'C'})
    assert r.returncode==0 and r.stdout==b'17 83\n',(r.returncode,r.stdout,r.stderr[-600:])
    return [x.split(b'trying cached file=',1)[1].strip() for x in r.stderr.splitlines() if b'trying cached file=' in x]
root=work/'raw-provider-tree';root.mkdir()
names=[b'lib\xff.so',b'lib\xef\xbf\xbd.so']
dirs=[b'dir\xff',b'dir\xef\xbf\xbd']
for i,(name,d,v) in enumerate(zip(names,dirs,[17,83])):
    di=os.fsencode(root)+b'/'+d;os.mkdir(di)
    cc([b'-nostdlib',b'-fPIC',b'-shared',b'-Wl,-soname,'+name,b'-Wl,--build-id=none',b'-o',di+b'/'+name],
        b'int v%d(void){return %d;}'%(i,v))
store=subprocess.check_output(['nix-store','--add',root]).strip()
physical=[store+b'/'+d+b'/'+name for d,name in zip(dirs,names)]
paths=[store+b'/'+dirs[i] for i in (1,0,1)]
out=work/'librequest.so'
cc([b'-nostdlib',b'-fPIC',b'-shared',b'-Wl,--no-as-needed',*physical,b'-Wl,-soname,librequest.so',
    b'-Wl,-rpath,'+b':'.join(paths),b'-Wl,--build-id=none',b'-o',out],
    b'extern int v0(void),v1(void); int x(void){return v0();} int y(void){return v1();}')
cc([b'-Wl,--no-as-needed',out,b'-Wl,--allow-shlib-undefined',b'-Wl,-rpath,$ORIGIN',b'-o',work/'app'],
    b'#include <stdio.h>\nextern int x(void),y(void);int main(void){printf("%d %d\\n",x(),y());}')
src=bytearray(out.read_bytes())
rows=dynamic(src);needed=[v for _,tag,v in rows if tag==1]
assert len(needed)==2
ends=[pos for pos,tag,_ in rows if tag==0]
assert ends[1]==ends[0]+16
struct.pack_into('<QQ',src,ends[0],1,needed[0])
original=work/'uncached';original.write_bytes(src);out.write_bytes(src)
assert not runapp()
# DYNAMIC retains dependency [FF, EF BF BD, FF]. RPATH repeats the second directory.
expected=b''.join(names[i]+b'\0'+b':'.join([b'='+physical[i]]*2)+b'\0' for i in (1,0))+b'\0'
res={}
for tool,name,accept in [(a.oracle,'upstream',True),(a.candidate,'candidate',a.candidate_accepts)]:
    out.write_bytes(b'sentinel');r=run([tool,'--build-resolution-cache','--output',out,original])
    row={'status':r.returncode,'error':r.stderr.decode('ascii','backslashreplace').strip(),'tool':h(tool.read_bytes())}
    if accept:
        assert r.returncode==0,row
        b=out.read_bytes()
        assert descriptor(b)==[expected],(name,[d.hex() for d in descriptor(b)],expected.hex())
        hits=runapp();assert set(hits)==set(physical),(hits,physical)
        eq=work/('again-'+name);again=run([tool,'--build-resolution-cache','--output',eq,out])
        assert again.returncode==0 and eq.read_bytes()==b
        # Change the descriptor's bytes only; the two real provider files and source RUNPATH stay same.
        stale=work/('stale-'+name);assert b.count(expected)==1
        damaged=expected.replace(b'=/',b'?/',1);stale.write_bytes(b.replace(expected,damaged))
        eq.write_bytes(b'sentinel');failed=run([tool,'--build-resolution-cache','--output',eq,stale])
        assert failed.returncode and eq.read_bytes()==b'sentinel'
        row.update(output=h(b),cached_paths=[x.hex() for x in hits],rerun_identical=True,stale_refused_preserved=True)
    else:
        assert r.returncode and out.read_bytes()==b'sentinel',row
    res[name]=row
print(json.dumps(dict(source=h(src),app=h((work/'app').read_bytes()),loader=h(a.loader.read_bytes()),store=os.fsdecode(store),
                      descriptor_hex=expected.hex(),provider_outputs=[17,83],provider_sha=[h(open(x,'rb').read()) for x in physical],cases=res),indent=2))
