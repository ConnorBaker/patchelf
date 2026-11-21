"""Compare the actual composed commands and standalone factors on original MIPS files."""
import argparse
import gzip
import hashlib
import json
import os
import runpy
from pathlib import Path
import struct
import subprocess
import tempfile

here=Path(__file__).resolve().parent
repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
def git(rev,name):
    return subprocess.check_output(['git','-C',repo,'show',rev+':'+name])
def sha(b):
    return hashlib.sha256(b).hexdigest()
root='research/production-cli-parity/foreign-official-mips-pages/'
factory=here.parent/'same-spelling-mode/replay.py'
assert sha(factory.read_bytes())=='69811005a6a193bd669ad9908d87c92f6168d3b9168e0bfd01f8b5d236f34230'
prepare=runpy.run_path(str(factory))
def summary(b):
    ph,sh=struct.unpack_from('<II',b,28)
    ps=[struct.unpack_from('<8I',b,ph+32*i) for i in range(struct.unpack_from('<H',b,44)[0])]
    ss=[struct.unpack_from('<10I',b,sh+40*i) for i in range(struct.unpack_from('<H',b,48)[0])]
    def va(x):
        owners=[p for p in ps if p[0]==1 and p[2]<=x<p[2]+p[4]]
        if len(owners)!=1:raise ValueError(f'{len(owners)} LOADs own virtual address {x}')
        p=owners[0]
        return p[1]+x-p[2]
    def rows(pos,size):
        ls=[]
        for i in range(pos,pos+size,8):
            k,n=struct.unpack_from('<II',b,i)
            if not k:return ls
            ls.append((k,n))
        raise ValueError('unterminated DYNAMIC')
    def observe(linked):
        try:
            if linked:
                s=next(s for s in ss if s[1]==6)
                pool=ss[s[6]][4];rs=rows(s[4],s[5])
            else:
                h=next(h for h in ps if h[0]==2);rs=rows(va(h[2]),h[4])
                roots=[n for k,n in rs if k==5]
                if len(roots)!=1:raise ValueError(f'{len(roots)} runtime string tables')
                pool=va(roots[0])
            return [[k,b[pool+n:b.index(0,pool+n)].decode('utf-8','backslashreplace')] for k,n in rs if k in (1,14,15,29)]
        except (ValueError,StopIteration,struct.error,IndexError) as err:
            return {'error':str(err) or type(err).__name__}
    return {'abi':b[7],'roles':{'linked':observe(True),'runtime':observe(False)},'sha':sha(b)}
p=argparse.ArgumentParser()
p.add_argument('--reference',type=Path,required=True)
p.add_argument('--product-zst',type=Path,required=True)
p.add_argument('--write-receipt',action='store_true')
a=p.parse_args()
product='9dd83a9b984a37dd32a8ead175d4e5bd6e405da4a9c9d382165d7483ace3a54f'
assert sha(a.reference.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
bs=bytearray(gzip.decompress(git('471decca',root+'version-filename-origin/source.gz')))
assert bs[772:780]==bytes(8)
bs[772:780]=bytes.fromhex('01000000cd000000')
assert sha(bs)=='763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea'
split=prepare['prepare'](bs,'split-order')
out={}
with tempfile.TemporaryDirectory(prefix='patchelf-osabi-path-') as tmp:
    w=Path(tmp);native=w/'lean';data=subprocess.check_output(['zstd','-dq','-c',a.product_zst])
    assert sha(data)==product
    native.write_bytes(data);native.chmod(0o700);del data
    def test(binary,original,args):
        src,dst=w/'source',w/'out';src.write_bytes(original);dst.write_bytes(b'sentinel')
        result=subprocess.run([binary,*args,'--output',dst,src],capture_output=True)
        assert src.read_bytes()==original
        content=dst.read_bytes()
        rec={'status':result.returncode,'stdout':result.stdout.decode(),'stderr':result.stderr.decode()}
        if result.returncode:rec['destinationUnchanged']=content==b'sentinel'
        else:rec['out']=summary(content)
        return rec,content
    scenarios=[(0,'linux'),(3,'sysv'),(0,'sysv'),(3,'linux'),(0,'freebsd'),(9,'sysv'),(9,'freebsd'),(127,'linux'),(0,'unknown-abi')]
    for kind,base in [('shared',bs),('split',split)]:
        for orig,target in scenarios:
            before=bytearray(base);before[7]=orig
            for path in ['/nonexistent','.']:
                for force in [False,True]:
                    tag=15 if force else 29
                    label=f'{kind}/{orig}/{target}/{path}/{tag}'; out[label]={'source':summary(before)}
                    abi=['--set-os-abi',target]
                    rpath=(['--force-rpath']if force else[])+['--set-rpath',path]
                    for editor,binary in [('cpp',a.reference),('lean',native)]:
                        entry={};out[label][editor]=entry
                        x,one=test(binary,before,abi+rpath)
                        rev,two=test(binary,before,rpath+abi)
                        assert x==rev and one==two
                        entry['group']=x
                        if target=='unknown-abi' or (path=='/nonexistent' and not force):
                            onlyA,afterA=test(binary,before,abi);entry['abiOnly']=onlyA
                            if onlyA['status']==0:
                                entry['abiThenPath']=test(binary,afterA,rpath)[0]
                            onlyP,afterP=test(binary,before,rpath);entry['pathOnly']=onlyP
                            if onlyP['status']==0:
                                entry['pathThenAbi']=test(binary,afterP,abi)[0]
    for binary in (a.reference,native):
        key='print-'+('lean' if binary==native else 'cpp')
        out[key]=test(binary,bs,['--set-rpath','.','--print-rpath','--set-os-abi','linux','--print-os-abi'])[0]
    q,_=next((q,h) for q,h in prepare['prog'](bs) if h[0]==0)
    watched=bytearray(bs)
    struct.pack_into('<8I',watched,q,0x6ffea000,7,0x400007,0x400007,1,1,4,1)
    for who,binary in [('cpp',a.reference),('lean',native)]:
        for target in ('sysv','linux'):
            out['watch-'+who+'-'+target]=test(binary,watched,['--set-os-abi',target])[0]
payload=(json.dumps(out,indent=2)+'\n').encode()
if a.write_receipt:(here/'native.json.gz').write_bytes(gzip.compress(payload,mtime=0))
else:assert payload==gzip.decompress((here/'native.json.gz').read_bytes())
print(72,'joined scenarios, both argv orders, two editors, two print-order and four byte-owner controls')
