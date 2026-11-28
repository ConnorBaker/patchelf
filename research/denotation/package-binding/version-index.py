"""Compare two GNU requester-local version assignments from the archived AArch64 package."""
import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CASE = ROOT / "research/production-cli-parity/runtime-path-stop/version-symbol-association"
ROW, NOMINAL, AUX = 65168, 766, 798
GUEST = """import ctypes as c, sys
h = c.CDLL(sys.argv[1], mode=int(sys.argv[2]))
info = (c.c_void_p*4)()
assert c.CDLL(None).dladdr(c.cast(h.answer,c.c_void_p), c.byref(info)) and info[1]
print(h.answer(), h.second_need(), c.string_at(info[1]+int(sys.argv[3]),1)[0])
"""

def get(b, p, n=8):
    return int.from_bytes(b[p:p+n], 'little')

def put(b, p, v, n=8):
    b[p:p+n] = v.to_bytes(n, 'little')

def prepare(w):
    with tarfile.open(CASE/'recorded-files.tar.gz') as bundle:
        b = bytearray(bundle.extractfile('source.so').read())
    assert get(b,ROW)==1 and get(b,ROW+16)==15
    # RPATH occupies row zero. The previous halfword supplies anchor's separate index.
    b[ROW:ROW+16], b[ROW+16:ROW+32] = b[ROW+16:ROW+32], b[ROW:ROW+16]
    rw = 64+56
    assert get(b,rw,4)==1 and get(b,rw+8)==ROW
    for field in (8,16,24):
        put(b,rw+field,get(b,rw+field)-4)
    for field in (32,40):
        put(b,rw+field,get(b,rw+field)+4)
    roots = {get(b,p):p for p in range(ROW,ROW+15*16,16)}
    assert get(b,ROW+15*16)==0 and get(b,roots[0x6ffffff0]+8)==NOMINAL
    assert get(b,roots[0x6ffffffe]+8)+22==AUX
    put(b,AUX,15,2)
    put(b,AUX+16,4,2)
    put(b,roots[0x6ffffff0]+8,0x10000+ROW-4)
    put(b,ROW-2,15,2)
    b[NOMINAL:NOMINAL+10] = b[ROW-4:ROW+6]
    # VERS_2 is the provider's legacy index 2. Dropping anchor's explicit version changes its call.
    (w/'versions').write_text("VERS_2 {};\nVERS_1 {} VERS_2;\n")
    (w/'provider.c').write_text("""
int api1(void){return 35;} int api2(void){return 88;}
int anchor1(void){return 61;} int anchor2(void){return 99;}
__asm__(".symver api1,api@VERS_1"); __asm__(".symver api2,api@@VERS_2");
__asm__(".symver anchor1,anchor@VERS_1"); __asm__(".symver anchor2,anchor@@VERS_2");
""")
    for directory in ['old','new']:
        (w/directory).mkdir()
    provider = w/'old/libhiapi.so'
    subprocess.run(['gcc','-fPIC','-nostdlib','-shared',w/'provider.c',
                    f'-Wl,--version-script={w}/versions,-soname,libhiapi.so','-o',provider],check=True)
    shutil.copyfile(provider,w/'new/libhiapi.so')
    return b,roots

def calls(p,addr):
    clean = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
    res = []
    for mode in (os.RTLD_LAZY,os.RTLD_NOW):
        q = subprocess.run([sys.executable,'-c',GUEST,p,str(mode),str(addr)],capture_output=True,env=clean)
        res.append(tuple(map(int,q.stdout.split())) if q.returncode==0 else q.returncode)
    return res

def check(w,old=None,candidate=None):
    orig,roots = prepare(w)
    files = {}
    def observe(name,b,addr,expected):
        p = w/name; p.write_bytes(b)
        actual = calls(p,addr); assert actual==[expected,expected],(name,actual,expected)
        files[name]=p
    def fresh_path(file):
        dynamic=subprocess.check_output(['readelf','-dW',file],text=True)
        assert dynamic.count('(RUNPATH)')==1 and '[$ORIGIN/new]' in dynamic and '(RPATH)' not in dynamic
        new=w/'new/libhiapi.so'; withdrawn=w/'withdrawn';new.rename(withdrawn)
        try:
            assert all(isinstance(rc,int) and rc!=0 for rc in calls(file,AUX))
        finally:
            withdrawn.rename(new)
    for delta in [0,1]:
        b=bytearray(orig); addr=AUX+delta; held=get(b,addr,1)
        # Reuse one static STT_FILE row as a one-byte STT_OBJECT at a fixed address.
        s=get(b,40); tab=get(b,s+17*64+24); rec=tab+17*24
        assert get(b,s+17*64+4,4)==2 and b[rec+4]==4
        struct.pack_into('<BBHQQ',b,rec+4,1,0,0xfff1,addr,1)
        src=w/f'original-{delta}';observe(src.name,b,addr,(35,61,held))
        manual=bytearray(b); put(manual,ROW,29)
        path=get(b,roots[5]+8)+get(b,ROW+8)
        assert b[path:path+12]==b'$ORIGIN/old\0'
        manual[path+8:path+11]=b'new'
        ordinary=manual
        if old:
            out=w/f'old-{delta}'; q=subprocess.run([old,'--print-rpath','--set-rpath','$ORIGIN/new','--output',out,src],capture_output=True)
            assert q.returncode==0 and q.stdout==b'$ORIGIN/old\n'
            results = calls(out,addr)
            assert all(v!=(35,61,held) for v in results),results
            print(f'old default SET at VA {addr}: {results}')
            ordinary=out.read_bytes()
            pre=bytearray(b);put(pre,roots[0x6ffffff0]+8,NOMINAL)
            snap=w/f'pre-{delta}';snap.write_bytes(pre)
            assert calls(snap,addr)==[(35,61,held)]*2
            for label,flags,source,tag in [('prebound',[],snap,29),('forced',['--force-rpath'],src,15)]:
                dst=w/f'{label}-{delta}'
                q=subprocess.run([old,*flags,'--set-rpath','$ORIGIN/new','--output',dst,source],capture_output=True)
                assert q.returncode==0 and get(dst.read_bytes(),ROW)==tag
                assert calls(dst,addr)==[(35,61,held)]*2
        if candidate:
            out=w/f'candidate-{delta}'; q=subprocess.run([candidate,'--print-rpath','--set-rpath','$ORIGIN/new','--output',out,src],capture_output=True)
            if q.returncode==0:
                assert q.stdout==b'$ORIGIN/old\n' and calls(out,addr)==[(35,61,held)]*2
                assert subprocess.check_output([candidate,'--print-rpath',out])==b'$ORIGIN/new\n'
                fresh_path(out)
            else:
                assert not out.exists()
            print(f'candidate at VA {addr}: exit {q.returncode}')
        aux=bytearray(ordinary);put(aux,AUX,29,2)
        observe(f'aux-{delta}',aux,addr,(35,99,29 if not delta else 0))
        mapped=bytearray(aux);put(mapped,ROW-2,29,2)
        observe(f'mapped-{delta}',mapped,addr,(35,61,29 if not delta else 0))
        assert get(mapped,NOMINAL+2,2)==get(mapped,NOMINAL+4,2)==15
        full=bytearray(mapped);put(full,NOMINAL+2,29,2);put(full,NOMINAL+4,29,2)
        observe(f'full-{delta}',full,addr,(35,61,29 if not delta else 0))
        rebound=bytearray(ordinary);put(rebound,roots[0x6ffffff0]+8,NOMINAL)
        observe(f'rebound-{delta}',rebound,addr,(35,61,held))
        assert get(rebound,AUX,2)==get(rebound,NOMINAL+2,2)==get(rebound,NOMINAL+4,2)==15
        if delta==0:
            hidden=bytearray(full)
            for loc in [ROW-2, NOMINAL+2]:
                put(hidden,loc,get(hidden,loc,2) | 0x8000,2)
            watch=0x10000+ROW-1
            # The package subscribes to the actual high byte of anchor's mapped field.
            struct.pack_into('<BBHQQ',hidden,rec+4,1,0,0xfff1,watch,1)
            observe('hidden',hidden,watch,(35,61,128))
            assert calls(files['hidden'],watch-1)==[(35,61,29)]*2
            hidden_src=bytearray(b);put(hidden_src,ROW-2,0x800f,2);put(hidden_src,NOMINAL+2,0x800f,2)
            struct.pack_into('<BBHQQ',hidden_src,rec+4,1,0,0xfff1,watch,1)
            observe('hidden-original',hidden_src,watch,(35,61,128))
            assert calls(files['hidden-original'],watch-1)==[(35,61,15)]*2
            different=bytearray(hidden)
            for loc in [ROW-2,NOMINAL+2]:
                put(different,loc,0x8004,2)
            observe('different',different,watch,(35,99,128))
        for name,index in [('full',29),('rebound',15)]:
            fresh_path(files[f'{name}-{delta}'])
            roster=subprocess.check_output(['readelf','--dyn-syms','-W',files[f'{name}-{delta}']],text=True)
            for sym in ['api','anchor']:
                assert f'{sym}@VERS_1 ({index})' in roster
        print(f'VA {addr}: source 35/61/{held}, aux 35/99, complete 35/61/{get(full,addr,1)}, rebound 35/61/{held}')
    # The same transported keys can also serve a caller that retains the loaded pointer itself.
    pointer=roots[0x6ffffff0]+8
    va=0x10000+pointer
    assert get(orig,pointer)==0x10000+ROW-4
    for delta in [-1,0]:
        addr=va+delta; held=orig[pointer+delta]
        def enroll(raw):
            wire=bytearray(raw)
            struct.pack_into('<BBHQQ',wire,rec+4,1,0,0xfff1,addr,1)
            return wire
        raw=enroll(orig); src=w/f'pointer-original-{delta}'
        observe(src.name,raw,addr,(35,61,held))
        transport=enroll(files['full-0'].read_bytes())
        assert get(transport,pointer)==get(raw,pointer)
        alt=w/f'pointer-renumber-{delta}'
        observe(alt.name,transport,addr,(35,61,held)); fresh_path(alt)
        if candidate:
            dst=w/f'pointer-public-{delta}'; dst.write_bytes(b'CANARY')
            r=subprocess.run([candidate,'--print-rpath','--set-rpath','$ORIGIN/new','--output',dst,src],capture_output=True)
            assert r.stdout==b'$ORIGIN/old\n'
            if r.returncode:
                assert dst.read_bytes()==b'CANARY'
            else:
                assert calls(dst,addr)==[(35,61,held)]*2
                fresh_path(dst)
            print(f'pointer VA {addr}, original byte {held}: candidate exit {r.returncode}, transported keys retain both calls')
    return files

def check_lean(w,files,sdk,mathlib):
    imports = [w, ROOT/'theory/.lake/build/lib/lean', ROOT/'editor/.lake/build/lib/lean',
               mathlib/'.lake/build/lib/lean', *mathlib.glob('.lake/packages/*/.lake/build/lib/lean')]
    env = os.environ | {'LEAN_PATH': os.pathsep.join(map(str,imports))}
    sources = [ROOT/'research/dynamic-path-window/insertion/placement/comparison/runtime-newtext/primary/sources/FiniteNeed.lean',
               HERE.parent/'PackageBinding.lean', HERE/'ElfInput.lean']
    for src in sources:
        shutil.copyfile(src,w/src.name)
        subprocess.run([sdk/'lean','-o',src.stem+'.olean',src.name],cwd=w,env=env,check=True)
    subprocess.run([sdk/'lean','-DwarningAsError=true','--run',HERE/'VersionTransport.lean',
                    *[files[k] for k in ('aux-0','full-0','rebound-0','hidden','different')]],cwd=w,env=env,check=True)
    subprocess.run([sdk/'lean','-DwarningAsError=true','--run',HERE/'VersionPivotSource.lean',
                    *[files[k] for k in ('original-0','original-1','pointer-original--1','pointer-original-0')]],
                   cwd=w,env=env,check=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--old',type=Path,help='historical editor known to publish the broken result')
    ap.add_argument('--candidate',type=Path,help='accepts safe outcomes or a clean refusal')
    ap.add_argument('--lean',type=Path,help='pinned Lean SDK bin directory for the original file reader and proof')
    ap.add_argument('--mathlib',type=Path,default=ROOT.parent/'mathlib4',help='built matching Mathlib checkout')
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='elf-local-join-') as tmp:
        files=check(Path(tmp),args.old and args.old.resolve(),args.candidate and args.candidate.resolve())
        if args.lean:
            check_lean(Path(tmp),files,args.lean.resolve(),args.mathlib.resolve())
