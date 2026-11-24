"""Compare candidate order and the process on the original and edited search path."""
import json,os,subprocess as sp,sys,tempfile
from pathlib import Path

def run(*args,stdin=None):
    return sp.run(args,input=stdin,capture_output=True,env={k:v for k,v in os.environ.items() if not k.startswith('LD_')})

def main(tools,d):
    real=d/'real'; real.mkdir()
    lib='libchoice.so'
    assert not run('cc','-shared','-fPIC','-nostdlib','-Wl,-soname,'+lib,'-x','c','-','-o',real/lib,stdin=b'int choice(void){return 31;}').returncode
    good=(real/lib).read_bytes()
    broken=[]
    for label,replaces in [('bad-class',[(4,0)]),('bad-elf-version',[(6,0)]),('both-invalid',[(4,0),(6,0)])]:
        dr=d/label;dr.mkdir();b=bytearray(good)
        for pos,v in replaces: b[pos]=v
        (dr/lib).write_bytes(b);broken.append(dr)
    bad=d/'incompatible';bad.mkdir()
    other=bytearray(good);other[4]=1 if good[4]==2 else 2
    (bad/lib).write_bytes(other)
    # A different ABI can represent the same architecture with two different
    # e_machine bytes on disk.
    foreign=[]
    if os.uname().machine == 'aarch64':
        asm=b'.text\n.global choice\n.type choice,%function\nchoice:\n mov w0,29\n ret\n'
        for label,abi,order,emul in [('real-elf32','ilp32','EL','aarch64linux32'),('real-elf64be','lp64','EB','aarch64linuxb')]:
            dr=d/label;dr.mkdir()
            obj=dr/'choice.o'
            assert not run('as','-mabi='+abi,'-'+order,'-o',obj,'-',stdin=asm).returncode
            assert not run('ld','-m',emul,'-shared','-soname',lib,'-o',dr/lib,obj).returncode
            assert b'AArch64' in run('readelf','-h',dr/lib).stdout
            foreign.append(dr)
    missing=d/'empty';missing.mkdir()
    nondir=d/'regular-file';nondir.write_text('not a directory')
    short=d/'short';short.mkdir();(short/lib).write_bytes(good[:7])
    runner=d/'run'
    assert not run('cc','-x','c','-','-ldl','-o',runner,stdin=b'#include <dlfcn.h>\n#include <stdio.h>\nint main(int argc,char**argv){void*h=dlopen(argv[1],RTLD_NOW); if(!h){puts(dlerror());return 1;} int(*f)(void)=dlsym(h,"answer"); if(!f)return 2; printf("%d\\n",f());}').returncode
    results=[]
    for dirs in [*((f,real) for f in broken),*((f,real) for f in foreign),*((f,nondir,real) for f in foreign), (bad,real),(missing,bad,real),(bad,nondir,real),(nondir,bad,real),(bad,short,real),(missing,short,real),(short,missing,real)]:
        path=':'.join(map(str,dirs));src=d/'original'
        assert not run('cc','-shared','-fPIC','-nostdlib','-x','c','-','-x','none','-Wl,-rpath,'+path,'-L'+str(real),'-lchoice','-o',src,stdin=b'extern int choice(void);int answer(void){return choice();}').returncode
        assert run(tools[0],'--print-needed',src).stdout==b'libchoice.so\n'
        before=run(runner,src); source=src.read_bytes()
        for tool in tools:
            for printing in (False,True):
                out=d/'out';out.write_bytes(b'untouched')
                opts=['--print-needed','--print-execstack','--print-rpath'] if printing else []
                p=run(tool,*opts,'--shrink-rpath','--output',out,src)
                after=out.read_bytes()
                assert (after==b'untouched')==(p.returncode!=0) and src.read_bytes()==source
                result=run(tool,'--print-rpath',out).stdout if p.returncode==0 else b''
                app=run(runner,out) if p.returncode==0 else None
                if printing:
                    assert after==bare and p.returncode==exitCode
                    assert p.stdout.splitlines()[0]==path.encode(),(tool,dirs,p)
                else:
                    assert p.stdout==b'';bare=after;exitCode=p.returncode
                text=lambda b:b.decode(errors='backslashreplace').replace(str(d),'$CASE')
                results.append(dict(dirs=[f.name for f in dirs],tool=tool.name,printing=printing,original=[before.returncode,text(before.stdout)],exit=p.returncode,stdout=text(p.stdout),stderr=text(p.stderr),freshPath=text(result),process=None if app is None else [app.returncode,text(app.stdout)],sameAsBare=True if printing else None))
    return results
if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-provider-order-') as tmp:
        print(json.dumps(main([Path(p).resolve() for p in sys.argv[1:]],Path(tmp)),indent=2))
