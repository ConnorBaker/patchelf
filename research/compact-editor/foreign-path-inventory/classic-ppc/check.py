"""Run the unchanged upstream, two existing printf arguments, both public editors and a real loader."""
import argparse
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'active-storage'))
from replay import ELF, INTERP, RUNPATH, SOURCE, REPO, digest
from runtime import FILES, sha

def call(*cmd):
    p = subprocess.run(cmd, capture_output=True, env={'LC_ALL':'C', 'PATH':os.defpath}, timeout=15)
    return p.returncode, p.stdout.decode(), p.stderr.decode()

def fixture():
    return subprocess.check_output(['git','-C',REPO,'show',SOURCE+':tests/no-rpath-prebuild/no-rpath-pie-powerpc'])

def spelling(source, secondary):
    # Redirect only the existing relative pointer read by foo's original output call.
    e=ELF(source)
    start=e.named['.rodata'][3]+e.body('.rodata').index(b'This is foo()!')
    rel=e.named['.rela.dyn']
    slots=[off+8 for off in range(rel[4],rel[4]+rel[5],12) if e.read('III',off)[1:] == (22,start)]
    (slot,)=slots
    b=bytearray(source)
    struct.pack_into('>I',b,slot,e.named['.interp'][3]+(e.body('.interp').index(b'/foo/bar') if secondary else 0))
    return bytes(b)

def profile(b):
    e=ELF(b)
    info=e.inspect()
    rows=e.rows(e.body('.dynamic'))
    debug,=[info['dynamic']+8*i+4 for i,(t,_) in enumerate(rows) if t==21]
    got=e.named['.got']
    sym=e.named['.symtab']
    st=e.body('.strtab')
    root,=[e.read('I',i+4)[0] for i in range(sym[4],sym[4]+sym[5],sym[9])
           if st[e.read('I',i)[0]:].split(b'\0',1)[0]==b'_GLOBAL_OFFSET_TABLE_']
    compiled=e.read('I',got[4]+root-got[3])[0]
    return (len(b),len(e.ps),info['phdr'],info['dynamic'],debug,compiled,info['strtab'],info['paths'])

def run(a,d):
    editor,cpp,q=(Path(p).resolve() for p in (a.editor,a.cpp,a.qemu))
    lib=Path(a.lib).resolve()
    assert all(sha(lib/k)==v for k,v in FILES.items())
    (d/'lib').mkdir(); (d/'foo').mkdir()
    shutil.copyfile(lib/'ld-uClibc-1.0.34.so',d/INTERP[1:])
    (d/INTERP[1:]).chmod(0o755)
    (d/'lib/ld-uClibc.so.0').symlink_to(d/INTERP[1:])
    provider=d/'foo/libc.so.0'
    shutil.copyfile(lib/'libuClibc-1.0.34.so',provider)
    original=fixture()
    suite=d/'suite';tests=suite/'tests';(tests/'no-rpath-prebuild').mkdir(parents=True);(suite/'src').mkdir()
    (tests/'no-rpath-prebuild/no-rpath-pie-powerpc').write_bytes(original)
    script=subprocess.check_output(['git','-C',REPO,'show',SOURCE+':tests/no-rpath-pie-powerpc.sh'])
    for tool in (cpp,editor):
        exe=suite/'src/patchelf'
        exe.unlink(missing_ok=True);exe.symlink_to(tool)
        result=subprocess.run(['sh','-e'],input=script,cwd=tests,capture_output=True,
                              env={'LC_ALL':'C','PATH':os.defpath,'srcdir':str(tests)},timeout=30)
        assert result.returncode==0,result.stderr
    expected='Hello World\nThis is foo()!\nThis is bar()!\nResult is 46\n'
    print('binaries',sha(editor),sha(cpp),sha(q))
    print('upstream no-rpath-pie-powerpc.sh: C++ and Lean passed')
    if a.baseline:
        src=d/'input';src.write_bytes(original)
        dst=d/'sentinel';dst.write_bytes(b'prior')
        result=call(a.baseline,'--set-interpreter',INTERP,'--set-rpath',RUNPATH,'--output',dst,src)
        assert result==(1,'','patchelf: uninspected interpreter memory readers\n') and dst.read_bytes()==b'prior'
        print('baseline',sha(Path(a.baseline)),result[2].strip())

    for name,b,arg in [('upstream',original,'This is foo()!'),('old-interpreter',spelling(original,False),'/lib/ld-uClibc.so.0'),('second-string',spelling(original,True),'/foo/bar')]:
        src=d/'input';src.write_bytes(b);src.chmod(0o755)
        srcout=expected.replace('This is foo()!',arg)
        want=(46,srcout,'')
        assert call(q,'-L',d,src)[0]==16
        assert call(q,'-L',d,'-E','LD_LIBRARY_PATH=/foo',src)==want
        assert call(q,'-cpu','e300c3','-L',d,'-E','LD_LIBRARY_PATH=/foo',src)==want
        assert call(q,'-cpu','750','-L',d,'-E','LD_LIBRARY_PATH=/foo',src)==want
        print(name,'original',digest(b),profile(b))
        args=('--set-interpreter',INTERP,'--set-rpath',RUNPATH)
        for exe in [cpp,editor]:
            out=d/'output';out.unlink(missing_ok=True)
            assert call(exe,*args,'--output',out,src)==(0,'','')
            out.chmod(0o755);data=out.read_bytes()
            printed=d/'printed'
            assert call(exe,'--print-interpreter',*args,'--output',printed,src)==(0,'/lib/ld-uClibc.so.0\n','')
            assert data==printed.read_bytes()
            for flag,value in [('--print-rpath',RUNPATH),('--print-interpreter',INTERP),('--print-needed','libc.so.0')]:
                assert call(exe,flag,out)==(0,value+'\n','')
            p,s=ELF(data),ELF(b)
            assert p.inspect()['symbols']==s.inspect()['symbols'] and all(l[-1]==65536 for l in p.ps if l[0]==1)
            assert p.inspect()['phdr']==52
            trace=call(q,'-L',d,'-E','LD_TRACE_LOADED_OBJECTS=1',out)
            assert trace[0]==0 and 'libc.so.0 => /foo/libc.so.0' in trace[1] and INTERP in trace[1] and not trace[2]
            observation=call(q,'-L',d,out)
            assert call(q,'-L',d,'-E','LD_BIND_NOW=1',out)==observation
            if exe==editor:
                assert observation==want and profile(data)[1:6]==profile(b)[1:6]
                assert p.rows(p.body('.dynamic'))[-1][0]==29
                assert p.named['.plt']==s.named['.plt'] and p.body('.rela.plt')==s.body('.rela.plt')
                assert p.body('.rela.dyn')==s.body('.rela.dyn') and p.body('.got')==s.body('.got')
            elif name=='upstream':
                assert observation==want
            elif name=='second-string':
                assert observation==(46,expected.replace('This is foo()!',''),'')
            print(name,'upstream-C++' if exe==cpp else 'Lean',digest(data),profile(data),repr(observation))
            provider.rename(d/'provider')
            rc,_,err=call(q,'-L',d,out)
            assert rc==16 and 'libc.so.0' in err
            (d/'provider').rename(provider)
    p=ELF(original)
    # No full RWX table once the memory extent ends one byte before the final PLT data word.
    for name in ('no-rwx','partial-plt'):
        b=bytearray(original);idx,load=next((i,l) for i,l in enumerate(p.ps) if l[0]==1 and l[1]==7)
        pos=p.ph+idx*p.pe
        at,value=(24,6) if name=='no-rwx' else (20,p.named['.plt'][3]+p.named['.plt'][5]-1-load[3])
        struct.pack_into('>I',b,pos+at,value)
        src.write_bytes(b);out.write_bytes(b'prior')
        rc,stdout,stderr=call(editor,*args,'--output',out,src)
        assert rc==1 and not stdout and out.read_bytes()==b'prior'
        print(name,rc,stderr.strip())

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline')
    for n in ('editor','cpp','qemu','lib'):parser.add_argument('--'+n,required=True)
    with TemporaryDirectory() as tmp:run(parser.parse_args(),Path(tmp))
