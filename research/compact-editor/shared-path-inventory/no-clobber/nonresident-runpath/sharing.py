"""Observe whole old pool, NAR references and real binding on active and dormant sharing."""
import argparse
from pathlib import Path
import os
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from packages import ENV, FLAG, build, parse, section, stopped, run

A='1'*31+'a'; B='2'*31+'b'; ABSENT='3'*31+'c'
SUFFIX='/nix/store/'+B+'-live'
OLD='providers:/nix/store/'+A+'-dead:'+SUFFIX
KEYS=[A+'-dead',B+'-live',ABSENT+'-absent']

def scan(tool,f):
    return sorted(run(tool,f,*KEYS).stdout.decode().splitlines())

def checks(d,cpp,lean,scanner,previous=None,ordinary=False):
    build(d)
    run('cc','-shared','-fPIC','-O2','-DFROZEN=10',d/'importer.c','-L'+str(d/'providers'),
        '-lretention-provider','-ldl','-Wl,--build-id=none,-soname,placeholder,-rpath,'+OLD,'-o',d/'link')
    original=(d/'link').read_bytes();rs=parse(original);dy=rs['.dynamic'];st=rs['.dynstr']
    bytes0=section(original,st)
    suffix=bytes0.index(SUFFIX.encode()+b'\0');old=bytes0.index(OLD.encode()+b'\0')
    vals=stopped(original,dy);soname=next(i for i,r in enumerate(vals) if r[0]==14)
    src=d/'model.so'
    for sharing in ['private','SONAME suffix','dormant NEEDED suffix']:
        raw=bytearray(original)
        if sharing=='SONAME suffix':struct.pack_into('<Q',raw,dy[4]+16*soname+8,suffix)
        if sharing=='dormant NEEDED suffix':
            assert 16*(len(vals)+1)<=dy[5]
            struct.pack_into('<QQ',raw,dy[4]+len(vals)*16,1,suffix)
        src.write_bytes(raw)
        assert scan(scanner,src)==[A,B]
        tools=[('upstream',cpp),('candidate',lean)]+([('previous',previous)] if previous else [])
        for label,tool in tools+([('ordinary',lean)] if ordinary else []):
            out=d/'out.so';p=run(tool,*([FLAG] if label!='ordinary' else []),'--print-rpath','--set-rpath','providers','--output',out,src)
            assert p.stdout==OLD.encode()+b'\n'
            assert run(tool,'--print-rpath',out).stdout==b'providers\n'
            new=out.read_bytes();old_window=section(new,st)
            seen=scan(scanner,out)
            positive=sharing!='private' and label not in ('previous','ordinary')
            assert seen==([A,B] if positive else ([B] if sharing=='SONAME suffix' else [])), (sharing,label,seen)
            wanted=bytes0 if positive else None
            if sharing=='private':
                actual=bytearray(bytes0)
                actual[old:old+len(OLD)]=b'providers\0'+b'X'*(len(OLD)-10)
                wanted=bytes(actual)
            if wanted is not None:assert old_window==wanted
            assert run(tool,'--print-needed',out).stdout==run(tool,'--print-needed',src).stdout
            p=subprocess.run([sys.executable,'-c',"import ctypes as c;print(c.CDLL('./out.so').bound())"],
                             cwd=d,env=ENV,capture_output=True,check=True)
            print(sharing,label,'hashes',','.join(seen) or 'none','old spelling',OLD.encode()+b'\0' in old_window,
                  'call',p.stdout.decode().strip(),flush=True)
            assert p.stdout==b'37\n' and src.read_bytes()==raw

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['upstream','candidate','scanner']:p.add_argument(k,type=Path)
    p.add_argument('--previous',type=Path)
    p.add_argument('--compare-ordinary',action='store_true',help='also measure the same candidate with the switch omitted')
    a=p.parse_args()
    with TemporaryDirectory(prefix='patchelf-path-nar-') as temp:
        checks(Path(temp),a.upstream.resolve(),a.candidate.resolve(),a.scanner.resolve(),
               a.previous.resolve() if a.previous else None,a.compare_ordinary)
