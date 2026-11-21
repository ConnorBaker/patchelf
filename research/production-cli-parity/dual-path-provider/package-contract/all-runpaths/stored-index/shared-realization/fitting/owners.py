"""Check the guarded package file entry on the installed Bash and a live GNU-hash export."""
import hashlib,json,os,struct,subprocess as sp,sys,tempfile
from pathlib import Path
sdk,upper,lower=map(Path,sys.argv[1:])
def run(src,name,out):
    return sp.run([sdk/'lean','--run',upper/'GuardedFile.lean',src,name,out],env=os.environ|{'LEAN_PATH':f'{upper}:{lower}'},capture_output=True)
def invoke(path):
    code='import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).PKG_SUFFIX())'
    return sp.check_output([sys.executable,'-c',code,path],env={'LC_ALL':'C'}).strip()
with tempfile.TemporaryDirectory() as tmp:
    d=Path(tmp); (d/'x.c').write_text('int PKG_SUFFIX(void) { return 37; }\n')
    sp.run(['cc','-shared','-nostdlib','-fPIC','-Wl,--build-id=none','-Wl,--hash-style=both','-Wl,-rpath,XPKG_SUFFIX','x.c','-o','suffix.so'],cwd=d,check=True)
    b=bytearray((d/'suffix.so').read_bytes()); sh=struct.unpack_from('<Q',b,40)[0]; size,count=struct.unpack_from('<HH',b,58)
    sec,=[i for i in range(sh,sh+size*count,size) if struct.unpack_from('<I',b,i+4)[0]==11]
    stride=struct.unpack_from('<Q',b,sec+56)[0]
    assert struct.unpack_from('<Q',b,sec+32)[0]==2*stride
    struct.pack_into('<Q',b,sec+32,stride);(d/'truncated.so').write_bytes(b)
    out=d/'out';out.write_bytes(b'sentinel');report={}
    for case,msg in [('suffix.so','source path is shared, capped, or lacks an exclusive slot'),('truncated.so','runtime symbol demand exceeds declared table')]:
        source=d/case;before=source.read_bytes();assert invoke(source)==b'37'
        result=run(source,'Z',out)
        assert result.returncode==1 and result.stderr.decode().strip()==msg,(case,result.stderr)
        assert out.read_bytes()==b'sentinel' and source.read_bytes()==before
        report[case]=[hashlib.sha256(before).hexdigest(),msg,37]
    src=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash')
    result=run(src,'$ORIGIN/../lib',out);assert result.returncode==0,result.stderr
    sha=hashlib.sha256(out.read_bytes()).hexdigest()
    assert sha=='dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc'
    report['Bash']=sha
    print(json.dumps(report,indent=2))
