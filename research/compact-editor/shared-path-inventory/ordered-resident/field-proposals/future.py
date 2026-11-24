"""Two changed NEEDEDs. A later allocation creates an admissible earlier suffix."""
import ctypes
import os
from pathlib import Path
import struct
import subprocess as sp
import sys
import tempfile
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from packages import decode

def sh(args,**kw):
    return sp.run(args,check=True,capture_output=True,**kw)
def lib(name,text,version=False):
    Path('provider.c').write_text(text)
    sh(['cc','-nostdlib','-shared','-fPIC','provider.c','-Wl,-soname,'+name,*(['-Wl,--version-script=version.map'] if version else []),'-o',name])
def poolrows(p):
    b=p.read_bytes(); pool,_,dyn,ver=decode(p); v=[]
    for at in range(dyn[4],dyn[4]+dyn[5],16):
        tag,i=struct.unpack_from('<QQ',b,at)
        if not tag:break
        if tag==1:v.append((pool[i:pool.index(0,i)].decode(),i,at+8))
    return pool,v,dyn
def guest(p):
    return sh([sys.executable,'-c','import ctypes as c,sys; d=c.CDLL(sys.argv[1]); print(d.call(),c.c_ubyte.in_dll(d,"watched").value)',str(p.resolve())]).stdout.strip()
def trial(base,root,reverse=False,offset=0):
    os.chdir(root)
    Path('version.map').write_text('ONE_1 { global: first; local: *; };')
    a,b,n='libfirst-old.so','libsecond-old.so','liba.so'
    lib(a,'int first(void){return 17;}',True);lib(b,'int second(void){return 5;}');lib(n,'int first(void){return 53;}',True)
    Path('client.c').write_text('extern int first(void),second(void); int call(void){return first()+second();}')
    sh(['cc','-fPIC','-c','client.c','-o','client.o'])
    Path('mark.ld').write_text('SECTIONS { .dynamic : { *(.dynamic) *(.dyn_marker) } } INSERT BEFORE .got;')
    p=Path('original.so')
    off=0
    for _ in range(2):
        Path('mark.s').write_text(f'.global watched\n.type watched,%object\n.section .dyn_marker,"aw",%progbits\n.set watched, .+({off})\n.size watched,1\n.section .note.GNU-stack,"",%progbits\n')
        sh(['cc','-c','mark.s','-o','mark.o'])
        sh(['cc','-shared','-nostdlib','client.o','mark.o',*([b,a] if reverse else [a,b]),'-Wl,-soname,guest.so,-rpath,$ORIGIN,-Tmark.ld','-o',p])
        pool,rows,dyn=poolrows(p)
        assert [e[0] for e in rows]==([b,a] if reverse else [a,b]),rows
        first=next(row for row in rows if row[0]==a)
        off=first[2]-dyn[4]-dyn[5]
    assert n.encode()+b'\0' not in pool and first[1]%256!=len(pool)%256
    span=(first[1]-len(pool)-(0 if reverse else len(n)+1)+offset)%256
    prefix='x'*span
    late=prefix+n
    assert len(late)<=255 and prefix
    lib(late,'int second(void){return 9;}')
    print('source',len(pool),rows,'later-prefix',span,'guest',guest(p),flush=True)
    assert guest(p)==f'22 {first[1]%256}'.encode()
    for label,exe in base:
        for query in [False,True]:
            o=Path('edited-'+label+'.so');o.write_bytes(b'sentinel')
            r=sp.run([exe,*(['--print-needed'] if query else []),'--replace-needed',a,n,'--replace-needed',b,late,'--output',o,p],capture_output=True)
            assert r.stdout==((''.join(row[0]+'\n' for row in rows)).encode() if query else b'')
            assert (r.returncode==0)==(offset==0 and (reverse or label in ('repair','offered'))),(label,reverse,offset,r.stderr)
            if r.returncode:
                assert o.read_bytes()==b'sentinel'; print(label,r.stderr.strip(),flush=True)
            else:
                pp,vv,_=poolrows(o); print(label,len(pp),[(x[1],x[2]) for x in vv],guest(o),flush=True)
                assert [v[0] for v in vv]==([late,n] if reverse else [n,late]) and guest(o)==f'62 {first[1]%256}'.encode()
if __name__=='__main__':
    paths=[str(Path(p).resolve()) for p in sys.argv[1:5]]
    root=Path(sys.argv[5]).resolve();root.mkdir()
    for reversed_order,off in [(False,0),(True,0),(False,1),(True,1)]:
        case=root/f"{int(reversed_order)}-{off}";case.mkdir()
        trial(list(zip(['old','repair','early','offered'],paths)),case,reversed_order,off)
