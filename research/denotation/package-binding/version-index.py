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
if len(sys.argv)==3:
    print(h.answer(), h.second_need())
    sys.exit(0)
info = (c.c_void_p*4)()
assert c.CDLL(None).dladdr(c.cast(h.answer,c.c_void_p), c.byref(info)) and info[1]
def held(): return c.string_at(info[1]+int(sys.argv[3]),1)[0]
if len(sys.argv)>4:
    print(getattr(h,sys.argv[4])(), held())
else:
    print(h.answer(), h.second_need(), held())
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

def calls(p,addr,symbol=None):
    clean = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
    res = []
    for mode in (os.RTLD_LAZY,os.RTLD_NOW):
        args=[sys.executable,'-c',GUEST,p,str(mode)]
        if addr is not None:
            args.append(str(addr))
        if symbol:
            args.append(symbol)
        q = subprocess.run(args,capture_output=True,env=clean)
        res.append(tuple(map(int,q.stdout.split())) if q.returncode==0 else q.returncode)
    return res

def moved_dependency(tool, source, addr, expected):
    if tool is None:
        return
    old, new = 'libhiapi.so', 'libhiqpi.so'
    with tempfile.TemporaryDirectory(prefix='moved-', dir=source.parent) as tmp:
        moved = Path(tmp)
        requester, provider = moved/'requester.so', moved/'new'/new
        provider.parent.mkdir()
        shutil.copyfile(source.parent/'new'/old, provider)
        replace = ['--replace-needed', old, new, '--output']
        assert subprocess.check_output([tool, '--print-needed', *replace, requester, source]) == (old+'\n').encode()
        assert subprocess.check_output([tool, '--print-needed', requester]) == (new+'\n').encode()
        version_info = subprocess.check_output(['readelf','--version-info','-W',requester])
        owners = [line.split(b'File: ',1)[1].split()[0] for line in version_info.splitlines() if b'File: ' in line]
        assert owners == [new.encode()]
        assert calls(requester, addr) == [expected, expected]
        provider.unlink()
        assert all(isinstance(rc, int) and rc != 0 for rc in calls(requester, addr))
        repeat = moved/'repeat.so'
        subprocess.run([tool, *replace, repeat, requester], check=True)
        assert repeat.read_bytes() == requester.read_bytes()
    print(f'{source.name} after REPLACE and move: {expected}, withdrawal and repeat checked')

def check(w,old=None,candidate=None,follow=None,require_candidate=False):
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
    def candidate_output(src, dst, addr, expected):
        bare = w/(dst.name+'-without-print')
        assert subprocess.check_output([candidate,'--set-rpath','$ORIGIN/new','--output',bare,src]) == b''
        assert bare.read_bytes() == dst.read_bytes()
        assert subprocess.check_output([candidate,'--print-rpath',dst]) == b'$ORIGIN/new\n'
        assert calls(dst,addr) == [expected]*2
        fresh_path(dst)
        moved_dependency(follow, dst, addr, expected)
    def check_public(src,addr,expected,tool,may_refuse):
        if tool is None:
            return
        dst=w/(src.name+('-candidate' if may_refuse else '-historical'))
        dst.write_bytes(b'CANARY')
        q=subprocess.run([tool,'--print-rpath','--set-rpath','$ORIGIN/new','--output',dst,src],capture_output=True)
        assert q.stdout==b'$ORIGIN/old\n'
        if q.returncode:
            assert may_refuse and not require_candidate and dst.read_bytes()==b'CANARY', (src.name,q.stderr)
        elif may_refuse:
            candidate_output(src, dst, addr, expected)
        else:
            assert calls(dst,addr)==[expected]*2
            fresh_path(dst)
        print(f'{src.name} at VA {addr}: {dst.name} exit {q.returncode}')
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
                assert q.stdout==b'$ORIGIN/old\n'
                candidate_output(src, out, addr, (35,61,held))
            else:
                assert not require_candidate and not out.exists(), (src.name,q.stderr)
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
    def enroll(raw,addr):
        wire=bytearray(raw)
        struct.pack_into('<BBHQQ',wire,rec+4,1,0,0xfff1,addr,1)
        return wire
    for delta in [-1,0]:
        addr=va+delta; held=orig[pointer+delta]
        raw=enroll(orig,addr); src=w/f'pointer-original-{delta}'
        observe(src.name,raw,addr,(35,61,held))
        transport=enroll(files['full-0'].read_bytes(),addr)
        assert get(transport,pointer)==get(raw,pointer)
        alt=w/f'pointer-renumber-{delta}'
        observe(alt.name,transport,addr,(35,61,held)); fresh_path(alt)
        check_public(src,addr,(35,61,held),candidate,True)
    # Destination 29 is already used by a different imported version on this requester.
    raw=enroll(orig,va)
    for loc in (ROW-2,NOMINAL+2,AUX+16):
        put(raw,loc,29,2)
    path=get(raw,roots[5]+8)+get(raw,ROW+8)
    rq=bytearray(raw)
    for case,words,keys,aux_keys,declared,result in [
        ('original', [], (29,15), (15,29), (29,15), (35,99)),
        ('retag', [(ROW,29)], (29,29), (15,29), (29,15), (88,99)),
        ('merge', [(AUX,29)], (29,29), (29,29), (29,15), (88,99)),
        ('requirements', [(AUX+16,15)], (29,29), (29,15), (29,15), (35,61)),
        ('runtime', [(ROW-2,15)], (15,29), (29,15), (29,15), (35,99)),
        ('complete', [(NOMINAL+2,15),(NOMINAL+4,29)], (15,29), (29,15), (15,29), (35,99)),
    ]:
        for loc,value in words:
            put(rq,loc,value,2)
        if case=='retag':
            assert rq[path:path+12]==b'$ORIGIN/old\0'
            rq[path+8:path+11]=b'new'
        name='occupied-'+case
        observe(name,rq,va,(*result,140))
        # Follow each directory separately. GNU readelf's displayed version roster uses
        # DT_VERSYM even when it prints the independent section address in the heading.
        sh=get(rq,40)
        assert get(rq,sh+6*64+4,4)==0x6fffffff and get(rq,sh+7*64+4,4)==0x6ffffffe
        named=get(rq,sh+6*64+24)
        need=get(rq,sh+7*64+24)
        aux=need+get(rq,need+8,4)
        pool=get(rq,sh+get(rq,sh+7*64+40,4)*64+24)
        next_aux=aux+get(rq,aux+12,4)
        assert tuple(rq[pool+get(rq,pos+8,4):].split(b'\0',1)[0] for pos in (aux,next_aux))==(b'VERS_1',b'VERS_2')
        assert (get(rq,aux+6,2),get(rq,next_aux+6,2))==aux_keys
        assert (get(rq,named+2,2),get(rq,named+4,2))==declared
        base=get(rq,pointer)
        ph=get(rq,32)
        loads=(ph+i*56 for i in range(get(rq,56,2)))
        [mapped]=[get(rq,p+8)+base-get(rq,p+16) for p in loads if get(rq,p,4)==1 and
                  get(rq,p+16)<=base and base+6<=get(rq,p+16)+get(rq,p+32)]
        assert (get(rq,mapped+2,2),get(rq,mapped+4,2))==keys
    fresh_path(files['occupied-complete'])
    moved_dependency(follow, files['rebound-0'], AUX, (35,61,15))
    moved_dependency(follow, files['pointer-renumber-0'], va, (35,61,140))
    moved_dependency(follow, files['occupied-complete'], va, (35,99,140))
    for delta in (0,-1):
        addr=va+delta
        source=enroll(raw,addr)
        label=f'occupied-subscriber-{delta}'
        held=source[pointer+delta]
        observe(label,source,addr,(35,99,held))
        check_public(files[label],addr,(35,99,held),candidate,True)
        check_public(files[label],addr,(88,99,held),old,False)
    # GNU allocates slots zero through the highest Vernaux/Verdef key, including holes.
    hole = bytearray(files['pointer-original-0'].read_bytes())
    put(hole,AUX,29,2)
    source = w/'allocated-hole'
    source.write_bytes(hole)
    exchanged = bytearray(files['pointer-renumber-0'].read_bytes())
    put(exchanged,AUX,15,2)
    wrong = w/'outside-roster'
    wrong.write_bytes(exchanged)
    for data,size,key in [(hole,30,15),(exchanged,16,29)]:
        assert 1 + max(get(data,p,2) for p in (AUX,AUX+16)) == size
        assert all(get(data,p,2)==key for p in (ROW-2,ROW,NOMINAL+2,NOMINAL+4))
    assert calls(source,va)==[(88,99,140)]*2
    print('allocated GNU fallback',calls(source,None),'outside the new roster',calls(wrong,None))
    if candidate:
        out=w/'allocated-hole-candidate'
        q=subprocess.run([candidate,'--print-rpath','--set-rpath','$ORIGIN/new','--output',out,source],capture_output=True)
        assert q.stdout==b'$ORIGIN/old\n'
        if q.returncode:
            assert not out.exists()
        else:
            assert out.read_bytes()!=exchanged, 'published an out-of-bounds GNU version lookup'
            candidate_output(source,out,va,(88,99,140))
    return files

def check_upstream(tool,files):
    cases = [('original-0',798,15),('original-1',799,0),('pointer-original-0',130936,140),
             ('pointer-original--1',130935,0),('occupied-subscriber-0',130936,140),
             ('occupied-subscriber--1',130935,0)]
    for name,addr,held in cases:
        src=files[name]
        dst=src.with_name(name+'-upstream')
        assert subprocess.check_output([tool,'--print-rpath','--set-rpath','$ORIGIN/new','--output',dst,src])==b'$ORIGIN/old\n'
        assert subprocess.check_output([tool,'--print-rpath',dst])==b'$ORIGIN/new\n'
        rows=subprocess.check_output(['readelf','-dW',dst])
        assert rows.count(b'(RUNPATH)')==1 and b'[$ORIGIN/new]' in rows and b'(RPATH)' not in rows
        wire=bytearray(src.read_bytes())
        assert get(wire,ROW)==15 and wire[761:764]==b'old'
        put(wire,ROW,29)
        wire[761:764]=b'new'
        assert dst.read_bytes()==wire
        result=calls(dst,addr)
        if name.startswith('occupied-'):
            assert result==[(88,99,held)]*2
        else:
            assert all(isinstance(r,int) and r!=0 for r in result)
            lazy,now=calls(dst,addr,'second_need')
            assert lazy==(61,held) and isinstance(now,int) and now!=0
        print(f'upstream {name}: RUNPATH $ORIGIN/new, lazy/NOW {result}, original byte {held}')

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
                    *[files[k] for k in ('aux-0','full-0','rebound-0','hidden','different','occupied-original',
                                         'occupied-retag','occupied-merge','occupied-requirements','occupied-runtime','occupied-complete')],
                    w/'allocated-hole',w/'outside-roster'],cwd=w,env=env,check=True)
    subprocess.run([sdk/'lean','-DwarningAsError=true','--run',HERE/'VersionPivotSource.lean',
                    *[files[k] for k in ('original-0','original-1','pointer-original--1','pointer-original-0')]],
                   cwd=w,env=env,check=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--upstream',type=Path,help='check pinned upstream C++ 2b4b49d36 on all six original subscribers')
    ap.add_argument('--old',type=Path,help='historical editor known to publish the broken result')
    ap.add_argument('--candidate',type=Path,help='accepts safe outcomes or a clean refusal')
    ap.add_argument('--require-candidate',action='store_true',help='require the candidate to publish on every feasible paired input')
    ap.add_argument('--follow-up',type=Path,help='run ordinary dependency replacement on the working assignments and accepted candidate outputs')
    ap.add_argument('--lean',type=Path,help='pinned Lean SDK bin directory for the original file reader and proof')
    ap.add_argument('--mathlib',type=Path,default=ROOT.parent/'mathlib4',help='built matching Mathlib checkout')
    args=ap.parse_args()
    if args.require_candidate and not args.candidate:
        ap.error('--require-candidate needs --candidate')
    with tempfile.TemporaryDirectory(prefix='elf-local-join-') as tmp:
        files=check(Path(tmp),args.old and args.old.resolve(),args.candidate and args.candidate.resolve(),
                    args.follow_up and args.follow_up.resolve(), args.require_candidate)
        if args.upstream:
            check_upstream(args.upstream.resolve(),files)
        if args.lean:
            check_lean(Path(tmp),files,args.lean.resolve(),args.mathlib.resolve())
