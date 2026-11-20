"""Vary the declared row capacity while holding all active rows and pool bytes fixed."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
p=argparse.ArgumentParser()
for k in ('source','editor','world','out'):
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args()
a.out.mkdir()
orig=a.source.read_bytes()
ph=64+4*56
assert struct.unpack_from('<I',orig,ph)[0]==2
sh=struct.unpack_from('<Q',orig,40)[0]+21*64
dyn=struct.unpack_from('<Q',orig,ph+8)[0]
assert struct.unpack_from('<QQQQ',orig,dyn+31*16)==(0,1540,0,37)
def run(cmd):
    q=subprocess.run(cmd,cwd=a.world,capture_output=True,timeout=20)
    return [q.returncode,q.stdout.decode().strip(),q.stderr.decode().strip()]
def word(b,off,value):
    struct.pack_into('<Q',b,off,value)
out=[]
for sht,filesz,memsz in [(n,592,592) for n in (496,511,512,513,527,528,544)]+[(512,n,m) for n,m in ((512,512),(527,527),(528,528),(528,527),(527,528),(528,544),(544,528))]:
    b=bytearray(orig)
    word(b,sh+32,sht)
    word(b,ph+32,filesz)
    word(b,ph+40,memsz)
    stem=f'{sht}-{filesz}-{memsz}'
    src=a.out/stem
    src.write_bytes(b)
    src.chmod(0o755)
    target=a.out/(stem+'-set')
    target.write_bytes(b'untouched')
    invocation=run([a.editor,'--set-rpath','GLIBCXX_3.4.32','--output',target,src])
    if invocation[0]!=0:
        assert target.read_bytes()==b'untouched'
    else:
        target.chmod(0o755)
    out.append(dict(sht=sht,filesz=filesz,memsz=memsz,source=run([src,'--version']),
                    command=invocation,target=None if invocation[0] else run([target,'--version'])))
print(json.dumps(out,indent=2))
