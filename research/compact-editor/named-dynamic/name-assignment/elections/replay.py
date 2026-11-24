"""Compare name- and linkage-elected reads on a movable GNU provider and a PowerPC identity."""
import argparse
from collections import Counter
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

p=argparse.ArgumentParser(description=__doc__)
for arg in ['editor','cpp','uniform','traced']:
    p.add_argument('--'+arg,type=Path,required=arg=='editor')
args=p.parse_args()
repo=Path(__file__).resolve().parents[5]
def run(*argv,**kw):
    return subprocess.run(argv,capture_output=True,**kw)
def cc(*opts,code):
    run('cc','-x','c','-','-x','none',*opts,input=code.encode()).check_returncode()
def sections(b):
    endian='<' if b[5]==1 else '>'
    wide=b[4]==2
    sh,=struct.unpack_from(endian+('Q' if wide else 'I'),b,40 if wide else 32)
    sz,n,names=struct.unpack_from(endian+'3H',b,58 if wide else 46)
    origin,=struct.unpack_from(endian+('Q' if wide else 'I'),b,sh+names*sz+(24 if wide else 16))
    for j in range(sh,sh+n*sz,sz):
        off,kind=struct.unpack_from(endian+'2I',b,j)
        yield j,kind,b[origin+off:b.index(0,origin+off)]

with TemporaryDirectory() as dirname:
    w=Path(dirname)
    subjects={k:path.resolve() for k,path in vars(args).items() if path}
    os.chdir(w)
    old=w/'old';new=w/'new';old.mkdir()
    for lib,code in [('helper','int package_value(void){return 37;}'),('extra','int extra(void){return 5;}')]:
        name='lib'+lib+'.so'
        cc('-shared','-fPIC','-Wl,-soname,'+name,'-o',old/name,code=code)
    for fixture,path in [('with',['-Wl,-rpath,$ORIGIN/old']),('absent',[])]:
        cc('-Lold','-lhelper',*path,'-o',fixture,code='extern int package_value(void);int main(void){return package_value();}')
        b=Path(fixture).read_bytes(); pos,=[j for j,k,_ in sections(b) if k==6]
        for status,offset in [('unnamed',0),('nolink',40)]:
            out=bytearray(b);struct.pack_into('<I',out,pos+offset,0)
            source=Path(fixture+'-'+status);source.write_bytes(out);source.chmod(0o755)
            assert run(w/source,env={'LD_LIBRARY_PATH':str(old)}).returncode==37
    ppc=bytearray(subprocess.check_output(['git','-C',repo,'show','2b4b49d36:tests/no-rpath-prebuild/no-rpath-powerpc']))
    j,=[j for j,k,n in sections(ppc) if n==b'.text']
    flags,=struct.unpack_from('>I',ppc,j+8);struct.pack_into('>I',ppc,j+8,flags&~4)
    Path('ppc-data').write_bytes(ppc)
    for label,subject in subjects.items():
        def check(src,argv,success,stdout=None):
            out=w/'dest';out.write_bytes(b'sentinel');out.chmod(0o755)
            result=run(subject,*argv,'--output',out,src)
            assert (result.returncode==0)==success and (stdout is None or result.stdout==stdout),(label,src,argv,result)
            messages=result.stderr.decode().splitlines()
            observed=Counter(m[6:] for m in messages if m.startswith('AUDIT '))
            diagnostics=[m for m in messages if not m.startswith('AUDIT ')]
            assert bool(diagnostics) != success
            if not success:assert out.read_bytes()==b'sentinel'
            print(label,src,argv[0],result.returncode,result.stdout,diagnostics,dict(observed))
            return out
        is_selected=label in ('editor','traced')
        for source,printed,ok in [('with',b'$ORIGIN/old\n',True),('with-unnamed',b'$ORIGIN/old\n',is_selected),
                ('absent-unnamed',b'\n',False),('with-nolink',b'$ORIGIN/old\n',label=='cpp')]:
            emitted=printed if ok or (is_selected and source=='absent-unnamed') else b''
            out=check(source,['--print-rpath','--set-rpath','$ORIGIN/new'],ok,emitted)
            if ok:
                assert run(subject,'--print-rpath',out).stdout == b'$ORIGIN/new\n'
                if source=='with-nolink':
                    assert b'$ORIGIN/new' in run('readelf','-dW',out).stdout and b'$ORIGIN/new' in run('objdump','-p',out).stdout
                old.rename(new)
                assert run(out,env={'LC_ALL':'C'}).returncode==37
                new.rename(old)
                assert run(out,env={'LC_ALL':'C'}).returncode!=37
                if source=='with-nolink':
                    b=out.read_bytes(); j,=[j for j,k,_ in sections(b) if k==6]
                    assert struct.unpack_from('<I',b,j+40)[0]==0
        for source,ok in [('with',True),('with-unnamed',False)]:
            out=check(source,['--add-needed','libextra.so'],ok,b'')
            if ok:
                assert b'libextra.so\n' in run(subject,'--print-needed',out).stdout
                assert run(out,env={'LC_ALL':'C'}).returncode==37
                provider=old/'libextra.so'; hidden=old/'retired'; provider.rename(hidden)
                assert run(out,env={'LC_ALL':'C'}).returncode!=37
                hidden.rename(provider)
        for source,argv,ok in [('with-nolink',['--add-debug-tag'],True),
                ('ppc-data',['--replace-needed','absent','other'],label!='uniform')]:
            out=check(source,argv,ok,b'')
            if ok:assert out.read_bytes()==Path(source).read_bytes()
