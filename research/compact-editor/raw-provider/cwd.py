"""Run the same package in three current directories before and after shrink."""
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(*argv,cwd=None,source=None):
    env={k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
    return subprocess.run(argv,cwd=cwd,env=env,input=source,capture_output=True)


def check(tools,home):
    lib='libshrink-cwd17.so'
    d,left,right,empty=[home/n for n in ('absolute','cwd17','cwd41','empty')]
    for path,value in ((d,29),(left,17),(right,41)):
        path.mkdir()
        assert run('cc','-shared','-fPIC','-Wl,-soname,'+lib,'-x','c','-','-o',path/lib,
                   source=f'int value(void){{return {value};}}'.encode()).returncode==0
    empty.mkdir()
    def values(file):
        ans=[]
        for cwd in (left,right,empty):
            r=run(file,cwd=cwd)
            ans.append(int(r.stdout) if r.returncode==0 else -r.returncode)
        return tuple(ans)
    cwd_only=(17,41,-127); fallback=(17,41,29); full=(29,29,29); missing=(-127,)*3
    cases=[
        ('',missing,'',missing,''),
        (':',cwd_only,'',missing,':'),
        ('.',cwd_only,'.',cwd_only,'.'),
        (f':{d}',fallback,str(d),full,f':{d}'),
        (f'{empty}:',cwd_only,'',missing,':'),
        (f'{empty}::{d}',fallback,str(d),full,f':{d}'),
        (f'.:{d}',fallback,f'.:{d}',fallback,f'.:{d}'),
        (f'{left}:{d}',(17,17,17),str(left),(17,17,17),str(left)),
    ]
    for i,(path,before,old,older,new) in enumerate(cases):
        src=home/f'input-{i}'
        assert run('cc','-x','c','-','-x','none','-L'+str(d),'-lshrink-cwd17','-Wl,-rpath,'+path,'-o',src,
                   source=b'#include <stdio.h>\nextern int value(void); int main(void){printf("%d\\n",value());}').returncode==0
        assert b'(RUNPATH)' in run('readelf','-dW',src).stdout and run(tools[0],'--print-rpath',src).stdout==os.fsencode(path)+b'\n'
        assert values(src)==before,(path,values(src),before)
        for j,tool in enumerate(tools):
            dst=home/f'out-{i}-{j}'
            r=run(tool,'--shrink-rpath','--output',dst,src)
            assert r.returncode==0,r.stderr
            dst.chmod(0o755)
            want=new if j==len(tools)-1 else old
            assert run(tool,'--print-rpath',dst).stdout==os.fsencode(want)+b'\n',(i,j,run(tool,'--print-rpath',dst).stdout,want)
            assert values(dst)==(before if j==len(tools)-1 else older),(i,j,values(dst))
        if path=='' and shutil.which('strace'):
            for alt,expected in [('',[]),('.', ['./'+lib]),(':',[lib]),('::',[lib]),('.:', ['./'+lib,lib])]:
                picked=home/'trace-source'
                assert run(tools[0],'--set-rpath',alt,'--output',picked,src).returncode==0
                picked.chmod(0o755)
                trace=home/'lookups'
                assert run('strace','-qq','-e','trace=openat','-o',trace,picked,cwd=empty).returncode==127
                reached=[line.split('"')[1] for line in trace.read_text().splitlines() if lib in line]
                assert [item for item in reached if not item.startswith('/')]==expected,(alt,reached)
        if path in (f':{d}',f'.:{d}'):
            for prefix in (str(d),f':{d}'):
                for j,tool in enumerate(tools):
                    dst=home/f'restricted-{j}'
                    r=run(tool,'--shrink-rpath','--allowed-rpath-prefixes',prefix,'--output',dst,src)
                    assert r.returncode==0 and not r.stdout and not r.stderr
                    dst.chmod(0o755)
                    absolute_only=path.startswith(':')
                    want=str(d) if absolute_only else path
                    assert run(tool,'--print-rpath',dst).stdout==os.fsencode(want)+b'\n'
                    assert values(dst)==(full if absolute_only else fallback)
        if path==f'{empty}:':
            dot=home/'explicit-dot'
            assert run(tools[0],'--set-rpath','.','--output',dot,src).returncode==0
            dot.chmod(0o755)
            assert run(tools[0],'--print-rpath',dot).stdout==b'.\n' and values(dot)==before
        if path==f'{left}:{d}':
            for j,tool in enumerate(tools):
                dst=home/f'prefix-{j}'
                assert run(tool,'--shrink-rpath','--allowed-rpath-prefixes',d,'--output',dst,src).returncode==0
                dst.chmod(0o755)
                assert run(tool,'--print-rpath',dst).stdout==os.fsencode(d)+b'\n' and values(dst)==full


if __name__=='__main__':
    with TemporaryDirectory(prefix='first-provider-guest-') as stage:
        check([Path(p).resolve() for p in sys.argv[1:]],Path(stage))
    print('All path readings and three-cwd process observations passed.')
