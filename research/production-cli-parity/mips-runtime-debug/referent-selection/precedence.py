"""Test an editor against the small, live alternate-referent source family."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import struct
import subprocess
from debug import probe

parser=argparse.ArgumentParser()
parser.add_argument("--inputs",required=True,type=Path,help="output of run.py")
parser.add_argument("--suite",required=True,type=Path)
parser.add_argument("--editor",required=True,type=Path)
parser.add_argument("--out",required=True,type=Path)
args=parser.parse_args()
inputs,suite,editor,out=[getattr(args,k).resolve() for k in ["inputs","suite","editor","out"]]
out.mkdir()
want=0x424000
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def rows(data):
    ph=struct.unpack_from("<I",data,28)[0]
    stride,count=struct.unpack_from("<HH",data,42)
    dyn,=[p for i in range(count) if (p:=struct.unpack_from("<8I",data,ph+i*stride))[0]==2]
    active=[]
    for i in range(dyn[4]//8):
        pos=dyn[1]+8*i
        tag,value=struct.unpack_from("<II",data,pos)
        if tag==0:break
        active.append((tag,value,pos,dyn[2]+8*i))
    return active
absTag,relTag=0x70000016,0x70000035
def coords(data):
    return [(tag,value if tag==absTag else (va+value)%2**32) for tag,value,pos,va in rows(data) if tag in [absTag,relTag]]
def rewrite(data,mode):
    b=bytearray(data)
    old=rows(b)
    if mode=='different-absolute':
        for tag,value,off,va in old:
            if tag==absTag:struct.pack_into('<I',b,off+4,0x420010)
    elif mode=='relative-only':
        kept=[r for r in old if r[0]!=absTag]
        for i,(tag,value,_,va) in enumerate(kept):
            pos,newVA=old[i][2:]
            if tag==relTag:value=(value+va-newVA)%2**32
            struct.pack_into("<II",b,pos,tag,value)
        struct.pack_into("<II",b,old[len(kept)][2],0,0)
    return b
def guest(p):
    cmd=[suite/'usr/bin/qemu-mipsel-static','-L',suite/'cross-mips/prefix/usr/mipsel-linux-gnu','-E',f'LD_LIBRARY_PATH={suite}/cross-mips/automake/tests',p]
    r=subprocess.run(cmd,capture_output=True,timeout=8)
    return [r.returncode,r.stdout.decode(),r.stderr.decode()]
report={}
for shape in ['named','missing']:
    for policy in ['agree','different-absolute','relative-only']:
        key=shape+'-'+policy
        p=out/(key+'-source'); p.write_bytes(rewrite((inputs/f'other-{shape}-source').read_bytes(),policy));p.chmod(0o755)
        start=probe(suite,p)
        if start['alternate']=='0x0' or start['named']!='0x0' or list(start['pointed_r_version'].values())!=[1]:
            raise RuntimeError((key,start))
        dest=out/(key+'-output')
        shutil.copyfile(p,dest); dest.chmod(0o755)
        run=subprocess.run([editor,'--force-rpath','--set-rpath','/new/location',dest],capture_output=True,text=True)
        g=guest(dest)
        report[key]=dict(source=sha(p),before=coords(p.read_bytes()),guest_before=guest(p),start=start,
                         rc=run.returncode,stderr=run.stderr,output=sha(dest),after=coords(dest.read_bytes()),
                         guest_after=g,initialized=probe(suite,dest) if g[0]==46 else None)
(out/'receipt.json').write_text(json.dumps(dict(binary=sha(editor),cases=report),indent=2)+'\n')
for k,v in report.items():
    print(k,v['rc'],v['stderr'].strip(),v['after'],v['guest_after'][0],
          v['initialized'] and [v['initialized']['named'],v['initialized']['alternate']])
