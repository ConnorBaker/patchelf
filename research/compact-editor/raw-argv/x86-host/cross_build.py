"""Compile a clean normal Lake target's generated sources for x86-64 Linux."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import sys
from tempfile import TemporaryDirectory


def cross_build(editor, sdk, debian, clang, lld, output):
    x = debian/'usr/x86_64-linux-gnu'
    g = debian/'usr/lib/gcc-cross/x86_64-linux-gnu/13'
    build = editor/'.lake/build'
    # Lake's link record identifies the exact closure that the native command uses.
    link_input = shlex.split((build/'bin/patchelf.rsp').read_text())
    files = sorted(Path(e.removesuffix('.o.export')) for e in link_input if e.endswith('.c.o.export'))
    files.append(editor/'Editor/output.cpp')
    assert files[0].is_file() and len({f.stem for f in files}) == len(files)
    with TemporaryDirectory(dir=output.parent) as work:
        def compile_one(source):
            dest = Path(work)/(source.stem+'.o')
            args = [clang,'--target=x86_64-linux-gnu','-O2','-ffunction-sections','-fdata-sections',
                    '-fPIC','-DNDEBUG','-DLEAN_EXPORTING','-I'+str(sdk/'include'),'--sysroot='+str(x),
                    '-isystem',x/'include']
            if source.suffix=='.cpp':
                args += ['-std=c++17','-isystem',x/'include/c++/13',
                         '-isystem',x/'include/c++/13/x86_64-linux-gnu']
            else:
                args += ['-Dlean_run_main=editor_run_bytes']
            subprocess.run([*args,'-c',source,'-o',dest],check=True)
            return dest

        with ThreadPoolExecutor(6) as pool:
            objects = list(pool.map(compile_one,files))
        lib, runtime = x/'lib', sdk/'lib'
        core = [runtime/'lean'/(n+'.a') for n in ('libStd','libInit','libleanrt','libleancpp','libcadical')]
        support = [runtime/(n+'.a') for n in ('libuv','libgmp','libssl','libcrypto','libc++','libc++abi','libunwind')]
        subprocess.run([lld,'--error-limit=0','-L'+str(lib),'-L'+str(runtime),'-m','elf_x86_64','-pie',
                        '-dynamic-linker','/lib64/ld-linux-x86-64.so.2','--gc-sections','-o',output,
                        lib/'Scrt1.o',lib/'crti.o',g/'crtbeginS.o',*objects,'--start-group',*core,*support,
                        g/'libgcc.a',lib/'libc_nonshared.a','--end-group',lib/'libc.so.6',lib/'libm.so.6',
                        lib/'ld-linux-x86-64.so.2',g/'crtendS.o',lib/'crtn.o'],check=True)


if __name__=='__main__':
    cross_build(*(Path(arg).resolve() for arg in sys.argv[1:]))
