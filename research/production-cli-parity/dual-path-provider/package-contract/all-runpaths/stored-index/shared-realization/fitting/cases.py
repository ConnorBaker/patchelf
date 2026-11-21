"""Run the fitting package operation and test retained overlapping bytes with original Bash derivatives."""
import hashlib,json,os,struct,subprocess as sp,sys,tempfile
from pathlib import Path
sdk,upper,lower=map(Path,sys.argv[1:])
src=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash').read_bytes()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(src)=='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
def rows(b):
    ph=struct.unpack_from('<Q',b,32)[0]; size,count=struct.unpack_from('<HH',b,54)
    ps=[struct.unpack_from('<IIQQQQQQ',b,ph+j*size) for j in range(count)]
    dyn,=[p for p in ps if p[0]==2]
    rs=[]
    for at in range(dyn[2],dyn[2]+dyn[5],16):
        t,i=struct.unpack_from('<QQ',b,at)
        if not t:break
        rs.append((at,t,i))
    base,=[i for _,t,i in rs if t==5]
    load,=[p for p in ps if p[0]==1 and p[3]<=base<p[3]+p[5]]
    return rs,load[2]+base-load[3]
rs,pool=rows(src)
tag,_,idx=next(x for x in rs if x[1] in (15,29));needed=next(at for at,t,i in rs if t==1)
start=pool+idx;stop=src.index(0,start);wanted=b'$ORIGIN/../lib'
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp);out=d/'destination';report={}
    for name in ['bash','suffix-b','suffix-X','early-NUL','early-control','too-long']:
        b=bytearray(src);w=wanted
        if name.startswith('suffix'):
            struct.pack_into('<Q',b,needed+8,stop-1-pool)
            if name=='suffix-X':b[stop-1]=88
        if name.startswith('early'):
            struct.pack_into('<Q',b,tag,15)
            b[start:start+6]=b'AXXXX\0';w=b'A'
            if name=='early-NUL':struct.pack_into('<Q',b,needed+8,idx)
        if name=='too-long':w=b'Q'*(stop-start+1)
        srcfile=d/name;srcfile.write_bytes(b);out.write_bytes(b'unchanged')
        p=sp.run([sdk/'lean','--run',upper/'FitFile.lean',srcfile,w.decode(),out],
                 cwd=upper,env=os.environ|{'LEAN_PATH':f'{upper}:{lower}'},capture_output=True)
        ok=name in ['bash','suffix-X','early-control'];assert p.returncode==(0 if ok else 1),(name,p.stderr)
        buf=out.read_bytes();zs=b.index(0,start)
        if ok:
            expected=bytearray(b);expected[tag]=15
            expected[start:zs]=w+b'\0'+b'X'*(zs-start-len(w)-1)
            assert buf==expected
            if name=='bash':assert sha(buf)=='dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc'
            if name=='early-control':assert [i for i,(x,y) in enumerate(zip(b,buf)) if x!=y]==[start+1]
        else:assert buf==b'unchanged'
        report[name]=dict(source=sha(b),result=sha(buf) if ok else None,error=p.stderr.decode().strip())
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'independent-readers'))
    from fixture import generate
    tag,_=generate(d)
    for case in ['mapped-missing','linked-missing']:
        b=bytearray((d/('split' if case=='mapped-missing' else 'path')).read_bytes())
        rs,pool=rows(b);idx=next(i for _,t,i in rs if t==29)
        if case=='mapped-missing':b[pool+idx+1]=ord('X')
        before=d/case;before.write_bytes(b);out.write_bytes(b'unchanged')
        r=sp.run([sdk/'lean','--run',upper/'FitFile.lean',before,'$ORIGIN',out],cwd=upper,
                 env=os.environ|{'LEAN_PATH':f'{upper}:{lower}'},capture_output=True)
        if case=='mapped-missing':
            assert r.returncode==0,r.stderr
            result=bytearray(b);result[tag]=15;result[pool+idx+1]=ord('O')
            assert out.read_bytes()==result
            assert sp.check_output([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).value())',out],env={'LC_ALL':'C'}).strip()==b'37'
        else:assert r.returncode==1 and out.read_bytes()==b'unchanged',r.stderr
        report[case]=dict(source=sha(b),result=sha(out.read_bytes()) if not r.returncode else None,error=r.stderr.decode().strip())
    print(json.dumps(report,indent=2))
