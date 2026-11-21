"""Replay the actual ee667bc1 fitting setter and independent mapped payload."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip, os, struct, subprocess, sys
editor,lean,lib=[Path(x).resolve() for x in sys.argv[1:]]
here=Path(__file__).resolve().parent
blob='471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz'
b=bytearray(gzip.decompress(subprocess.check_output(['git','show',blob],cwd=here)))
assert b[0x7e0:0x7ed]==bytes(13)
b[0x7e0:0x7ed]=b[404:417]
for off,val in [(0x54+8,0x4007e0),(0x54+12,0x4007e0),(52+4*32+16,2048),(52+4*32+20,2048)]:
    struct.pack_into('<I',b,off,val)
with TemporaryDirectory() as td:
    d=Path(td)
    for offset,label,want in [(0x5c,'watched',(224,148)),(0x5e,'adjacent',(64,64))]:
        struct.pack_into('<8I',b,52+10*32,0x60000099,0x840,0x400000+offset,0x400000+offset,1,1,4,1)
        src=d/label
        out=d/(label+'.out')
        src.write_bytes(b)
        subprocess.run([editor,'--set-interpreter','/lib/ld.xx.1','--output',out,src],check=True)
        seen=subprocess.check_output([lean,'--run',here/'WatchFit.lean',src,out],env=dict(os.environ,LEAN_PATH=str(lib)),text=True)
        expected=[f'(some {f.name}) file=[0] mapped='+str([(p,[v]) for p in [65536,32768,16384,8192,4096]]) for f,v in zip((src,out),want)]
        assert seen.splitlines()==expected
        print(seen,end='')
