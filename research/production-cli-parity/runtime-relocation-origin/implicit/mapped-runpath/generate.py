"""Build two isolated i386 providers and their PIE. Add a page-shadowing LOAD for the pool."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess

p=argparse.ArgumentParser()
for k in ('as','ld','out','host-libs'):
    p.add_argument('--'+k,type=Path,required=True)
args=vars(p.parse_args())
w=args['out'].resolve()
w.mkdir(exist_ok=False)
here=Path(__file__).resolve().parent
tools={k:args[k].resolve() for k in ('as','ld')}
env={**os.environ,'LD_LIBRARY_PATH':str(args['host_libs'].resolve())}
def run(k,*argv):
    subprocess.run([tools[k],*map(str,argv)],cwd=w,env=env,check=True)
for name,code in [('a',35),('b',88)]:
    (w/name).mkdir()
    run('as','--defsym',f'result={code}','-o',name+'/lib.o',here/'choice.s')
    run('ld','--build-id=none','-shared','-soname','libchoice.so','-o',name+'/libchoice.so',name+'/lib.o')
run('as','-o','app.o',here/'app.s')
run('ld','--build-id=none','-pie','--dynamic-linker','/lib/ld-linux.so.2','--section-start=.dynstr=0x8000',
    '-rpath','$ORIGIN/a','-o','source','app.o','-L','a','-lchoice')
b=bytearray((w/'source').read_bytes())
assert b.find(b'$ORIGIN/a')==4117 and struct.unpack_from('<8I',b,52+32*5)==(1,12288,40960,40960,0,0,4,4096)
clone=(len(b)+4095)//4096*4096
b.extend(bytes(clone-len(b)))
b.extend(b[4096:8192])
struct.pack_into('<8I',b,52+32*5,1,clone+2048,0x8800,0x8800,1,1,4,4096)
(w/'shadow').write_bytes(b)
(w/'shadow').chmod(0o755)
for f in ('source','shadow','a/libchoice.so','b/libchoice.so'):
    print(f,hashlib.sha256((w/f).read_bytes()).hexdigest())
