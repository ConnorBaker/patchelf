"""Compare input selection, real relocation use, and warning publication."""
from pathlib import Path
import hashlib
import runpy
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
base=runpy.run_path(str(HERE.parents[1]/'check.py'))
link,run,rows,named,LIB=(base[k] for k in ('link','run','rows','named','LIB'))
BUILD=['--build-resolution-cache']


def linked(d,name,search,needed):
    out=d/name
    flags=['-L'+str(d/'lib'),'-lstable'] if needed else []
    subprocess.run(['cc','-nostdlib','-fPIE','-pie','-Wl,--build-id=none,--no-dynamic-linker,--no-as-needed',
                    '-Wl,-T'+str(HERE/'aux.ld'),'-Wl,-rpath,'+str(search),HERE/'aux.S',*flags,'-o',out],check=True)
    assert [p[0] for _,p in rows(out.read_bytes())]==[6,1]
    assert subprocess.check_output([out])==b''
    return out


def check(d,joined,readers,final,cpp):
    lib,miss=d/'lib',d/'miss'
    lib.mkdir(); miss.mkdir()
    link(lib/LIB,'int value(void){return 17;}','-Wl,--build-id=none','-Wl,-soname,'+LIB)
    guest=linked(d,'aux',lib,True)
    empty=linked(d,'empty',lib,False)
    missing=linked(d,'missing',miss,True)
    pub=d/'out'
    assert b'requires one PT_DYNAMIC' in run(joined,BUILD,guest,pub)[2]
    expected=LIB.encode()+b'\0='+bytes(lib/LIB)+b'\0\0'
    for label,tool in [('readers',readers),('final',final),('C++',cpp)]:
        rc,stdout,stderr,b=run(tool,['--debug',*BUILD],guest,pub)
        assert rc==0 and not stdout and b'resolved '+LIB.encode() in stderr
        note,=[s for k,s in named(b) if k==b'.note.nixos.ldcache']
        n,=struct.unpack_from('<I',b,note[4]+4)
        assert b[note[4]+20:note[4]+20+n]==expected
        assert rows(b)[0][1][0]==6
        pub.chmod(0o755)
        assert subprocess.check_output([pub])==expected
        print(label,'named descriptor equals exact descriptor printed by running AT_PHDR guest')
    for src,reason in [(empty,b'no DT_NEEDED entries or run path to resolve'),(missing,b'no libraries resolved against the run path')]:
        flags=BUILD if src==missing else ['--set-rpath',str(miss),*BUILD]
        for tool in [readers,final,cpp]:
            rc,_,stderr,b=run(tool,flags,src,pub)
            assert rc==0 and reason in stderr and not any(k==b'.note.nixos.ldcache' for k,s in named(b))
            assert subprocess.check_output([cpp,'--print-rpath',pub])==bytes(miss)+b'\n'
        print(src.name,'warning, expected published pathname and no cache')
    assert not run(final,BUILD,guest,pub)[0]
    stale=d/'stale'
    raw=bytearray(pub.read_bytes())
    _,_,ss=base['cache'].sections(raw)
    dyn,=[s for s in ss if s[1]==6]
    nt,=[i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',raw,i)[0]==1]
    struct.pack_into('<QQ',raw,nt,21,0)
    stale.write_bytes(raw)
    for tool in [readers,final,cpp]: assert b'already present' in run(tool,BUILD,stale,pub)[2]
    print('stale marker plus empty dependency set refuses and preserves destination')
    ordinary=d/'ordinary.so'
    link(ordinary,'extern int value(void); int package_status(void){return value();}',
         '-Wl,--build-id=none','-Wl,-rpath,'+str(lib),'-L'+str(lib),'-lstable')
    raw=bytearray(ordinary.read_bytes())
    ph,= [i for i,p in rows(raw) if p[0]==2]
    struct.pack_into('<I',raw,ph,0x60012345)
    ordinary.write_bytes(raw)
    for tool in [readers,final]:
        assert b'uninspected resolution-note memory readers' in run(tool,BUILD,ordinary,pub)[2]
    assert not run(cpp,BUILD,ordinary,pub)[0]
    print('named-only JMPREL source: C++ publishes; both Lean readers refuse uninspected relocations')
    src=Path('/usr/bin/true'); b=src.read_bytes()
    flags=['--set-os-abi','FreeBSD',*BUILD]
    with open('/dev/full','wb',buffering=0) as full:
        for tool,wanted in [(readers,1),(final,0),(cpp,0)]:
            pub.write_bytes(b'unpublished')
            res=subprocess.run([tool,*flags,'--output',pub,src],stderr=full,stdout=subprocess.PIPE)
            assert res.returncode==wanted and not res.stdout
            assert pub.read_bytes()==(b'unpublished' if wanted else b[:7]+bytes([9])+b[8:])
            print('non-debug full warning sink',wanted,'destination',('sentinel' if wanted else 'ABI 9'))
if __name__=='__main__':
    ts=[Path(s).resolve() for s in sys.argv[1:]]
    print('SHA-256',*[hashlib.sha256(t.read_bytes()).hexdigest() for t in ts])
    with tempfile.TemporaryDirectory() as td: check(Path(td),*ts)
