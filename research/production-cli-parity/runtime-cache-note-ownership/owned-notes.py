"""Check numeric ownership of the proposed Nix cache across native path edits."""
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
for k in ('cli','oracle','requester','app','loader','libc-dir'):p.add_argument('--'+k,required=True,type=Path)
args=p.parse_args()
cli,oracle,requester,app,loader,libdir=[v.resolve() for v in vars(args).values()]
h=lambda b:hashlib.sha256(b).hexdigest()
source=requester.read_bytes()
def hw(b,off):return struct.unpack_from('<H',b,off)[0]
def xw(b,off):return struct.unpack_from('<Q',b,off)[0]
def ww(b,off):return struct.unpack_from('<I',b,off)[0]
base=xw(source,32)
stride=hw(source,54)
pht=[base+i*stride for i in range(hw(source,56))]
records=[p for p in pht if ww(source,p)==4]
def cache(p,b):
    loc=xw(b,p+8)
    return b[loc+12:loc+18]==b'NixOS\0' and ww(b,loc+8)==0x63a86cb6
needle,=[p for p in records if cache(p,source)]
other,=[p for p in records if not cache(p,source)]
off=xw(source,needle+8)
size=xw(source,needle+32)
length=ww(source,off+4)
descriptor=source[off+20:off+20+length]
assert descriptor.startswith(b'libz.so.1\0=') and descriptor.endswith(b'\0\0')
assert source.count(b'.note.nixos.ldcache\0')==1
hidden=source.replace(b'.note.nixos.ldcache\0',b'.note.nixos.hidden0\0')
dup=bytearray(hidden);dup[other:other+stride]=dup[needle:needle+stride]
packed=bytearray(hidden)
# Replace the original payload by two valid, bounded NixOS records.
def record(data,n):
    assert n>=20+len(data)
    return struct.pack('<III',6,n-20,0x63a86cb6)+b'NixOS\0\0\0'+data.ljust(n-20,b'\0')
packed[off:off+size]=record(b'bad\0?/unused\0\0',40)+record(b'libz.so.1\0?/store\0\0',size-40)
sht=xw(source,40);shs=[sht+i*64 for i in range(hw(source,60))]
note_section,=[s for s in shs if ww(source,s+4)==7 and xw(source,s+24)==off and xw(source,s+32)==size]
# A second non-alloc section borrows a byte in the record.
borrow=bytearray(hidden)
ordinary,=[s for s in shs if ww(source,s+4)==1 and xw(source,s+8)==48]
struct.pack_into('<QQ',borrow,ordinary+24,off+20,1)
seen={}
with tempfile.TemporaryDirectory(prefix='owned-note-') as name:
    wd=Path(name)
    old=subprocess.check_output([oracle,'--print-rpath',requester]).decode().strip()
    first,z=old.split(':')
    for kind,b in [('canonical',source),('hidden',hidden),('duplicate-segments',dup),('two-records',packed),('borrowed',borrow)]:
        for action in ('set','set+identity-replacement'):
            case=wd/(kind+action);case.mkdir();shutil.copy2(app,case/'app')
            inp=case/'source';inp.write_bytes(b);out=case/'librequest.so';out.write_bytes(b'unchanged')
            opts=['--set-rpath',first]
            if action!='set':opts+=['--replace-needed','libz.so.1','libz.so.1']
            result=subprocess.run([cli,*opts,'--output',out,inp],capture_output=True)
            row=dict(input=h(b),status=result.returncode,diagnostic=result.stderr.decode().strip())
            seen[kind+'-'+action]=row
            if kind in ('canonical','hidden'):
                assert result.returncode==0,row
                target=out.read_bytes()
                zero=bytes(size)
                assert target[off:off+size]==zero and descriptor not in target
                assert subprocess.check_output([oracle,'--print-rpath',out]).decode().strip()==first
                run=subprocess.run([loader,'--inhibit-cache',case/'app'],capture_output=True,env={'LC_ALL':'C','LD_DEBUG':'libs','LD_LIBRARY_PATH':str(libdir)})
                assert run.returncode==127 and b'libz.so.1: cannot open shared object file' in run.stderr
                assert b'trying cached file=' not in run.stderr
                row.update(target=h(target),exit=run.returncode,scrubbed=size,newpath=first)
            else:
                assert result.returncode!=0 and out.read_bytes()==b'unchanged',row
                row.update(destination_preserved=True)
            assert inp.read_bytes()==b
print(json.dumps(dict(cli=h(cli.read_bytes()),source=h(source),oracle=h(oracle.read_bytes()),loader=h(loader.read_bytes()),cases=seen),indent=2))
