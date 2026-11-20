"""Distinguish failure of the first-cut placement from requested path infeasibility."""
from pathlib import Path
import hashlib
import json
import struct
import subprocess
import sys
binary, sample, guest, loader, work = map(lambda s: Path(s).resolve(),sys.argv[1:])
work.mkdir(exist_ok=False)
data=bytearray(sample.read_bytes())
def word(off):
    return struct.unpack_from('<I',data,off)[0]
ph = [word(28)+32*i for i in range(struct.unpack_from('<H',data,44)[0])]
load, = [p for p in ph if word(p)==1 and word(p+8)==0]
dyn, = [p for p in ph if word(p)==2]
fields={word(i):i+4 for i in range(word(dyn+4),word(dyn+4)+word(dyn+16),8)}
old=word(fields[5]); oldsize=word(fields[10])
assert data[old:old+oldsize] == b'\0xx/aaa\0' and word(fields[29])==1
base=word(load+16); assert base==word(load+20) and data[base:base+16]==bytes(16)
sections=[word(32)+40*i for i in range(struct.unpack_from('<H',data,48)[0])]
sh, = [i for i in sections if word(i+4)==3 and word(i+12)==old and word(i+16)==old]
assert all(word(i+4)==8 or word(i+20)==0 or word(i+16)+word(i+20)<=base or base+16<=word(i+16) for i in sections)
data[base]=0x5a
def publish(name,blob):
    dest=work/name;dest.write_bytes(blob);dest.chmod(0o755);return dest
src=publish('source',data)
dest=publish('output',b'untouched')
attempt=subprocess.run([binary,'--set-rpath','xx/bbb','--output',dest,src],capture_output=True)
assert attempt.returncode and b'unowned backing' in attempt.stderr and dest.read_bytes()==b'untouched'
new=base+8
for pos,value in [(fields[5],new),(sh+12,new),(sh+16,new),(load+16,new+oldsize),(load+20,new+oldsize)]:
    struct.pack_into('<I',data,pos,value)
data[new:new+oldsize] = b'\0xx/bbb\0'
alt=publish('alternative',data)
def observe(file):
    return dict(sha=hashlib.sha256(file.read_bytes()).hexdigest(),path=subprocess.check_output(
        [binary,'--print-rpath',file]).decode().strip(),guest=subprocess.run([guest,'-L',loader,file]).returncode)
a,b=observe(src),observe(alt)
assert a['guest']==b['guest']==35 and a['path']=='xx/aaa' and b['path']=='xx/bbb'
print(json.dumps(dict(source=a,alternative=b,cut=base,chosen=new,stderr=attempt.stderr.decode().strip()),indent=2))
