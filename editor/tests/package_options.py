"""Observe versioned bindings and default-directory selection in fresh glibc processes."""
import os
import shutil
import struct
from pathlib import Path

from rename import fixture, symbol_names


def check(reference, compact, work, library, sections, run):
    d = work / 'package-options'
    d.mkdir()
    versions(reference, compact, d, library, sections, run)
    default_library(reference, compact, d, library, sections, run)


def versions(reference, compact, d, library, sections, run):
    provider, guest, probe = [d/n for n in ('libapi.so', 'guest', 'lookup')]
    fixture(provider, 'gnu', library)
    run(['cc', Path(__file__).with_name('rename_lookup.c'), '-ldl', '-o', probe])
    run(['cc', '-x', 'c', '-', '-x', 'none', '-L'+str(d), '-lapi', '-Wl,-rpath,$ORIGIN', '-o', guest],
        data='#include <stdio.h>\nextern int old(void),vapi(void);\n'
             '__asm__(".symver old,vapi@V1");\nint main(void){printf("%d %d\\n",old(),vapi());}')
    moved = d/'moved'
    moved.mkdir()

    def execute(lib, app):
        shutil.copy2(lib, moved/'libapi.so')
        shutil.copy2(app, moved/'guest')
        return run([moved/'guest']).stdout.strip()

    mapping = d/'map'
    mapping.write_text('vapi fresh_api\n')
    name = d/'name'
    name.write_text('vapi')
    clear = ['--clear-symbol-version', '@'+str(name)]
    rename = ['--rename-dynamic-symbols', mapping]
    assert execute(provider, guest) == '11 22'
    ordinal = str(symbol_names(provider, sections).index('vapi'))

    for tool in (reference, compact):
        lib, app = [d/n for n in ('clear.so','clear-app')]
        for source, out in ((provider,lib),(guest,app)):
            run([tool,*clear,'--output',out,source])
            old = bytearray(source.read_bytes())
            table = next(s for s in sections(old)[2] if s[1] == 0x6fffffff)
            for i,n in enumerate(symbol_names(source,sections)):
                if n == 'vapi':
                    struct.pack_into('<H',old,table[4]+i*2,1)
            assert out.read_bytes() == old
        assert run([probe,lib,'vapi',ordinal,'fresh_api','unversioned']).stdout.split()[:4] == ['22','-1','-1','22']
        assert [execute(lib,guest),execute(provider,app),execute(lib,app)] == ['22 22','11 11','22 22']
        # The input's RUNPATH still supplies libapi. A clean process needs an
        # explicit directory for libc after the requesting executable sets NODEFLIB.
        shutil.copy2(provider,moved/'libapi.so')
        libc = Path(run(['cc','-print-file-name=libc.so.6']).stdout.strip()).resolve()
        clean_env = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
        for opts in (clear+['--no-default-lib'],['--no-default-lib']+clear):
            dst = moved/'guest'
            run([tool,*opts,'--output',dst,guest])
            failed = run([dst],env=clean_env,ok=False)
            assert failed.returncode == 127 and 'libc.so.6' in failed.stderr
            assert run([dst],env={**clean_env,'LD_LIBRARY_PATH':str(libc.parent)}).stdout == '11 11\n'
        for opts in (clear+rename,rename+clear):
            dst = d/'compound.so'
            dst.write_bytes(b'prior')
            p = run([tool,*opts,'--output',dst,provider],ok=False)
            if tool == compact:
                assert p.returncode and dst.read_bytes() == b'prior'
            else:
                assert p.returncode == 0
                assert run([probe,dst,'fresh_api',ordinal,'vapi','unversioned']).stdout.split()[:4] == ['11','-1','-1','11']
        no_change = d/'absent'
        shutil.copy2(provider,no_change)
        no_change.chmod(0o751)
        for file,args,rewrites in ((no_change,[],False),
                                   (no_change,['--clear-symbol-version','unused_name'],True),
                                   (lib,clear+clear,True)):
            before = file.read_bytes()
            os.utime(file,ns=(123456789,123456789))
            mode = file.stat().st_mode
            run([tool,*args,file])
            assert file.read_bytes() == before and file.stat().st_mode == mode
            assert (file.stat().st_mtime_ns != 123456789) == rewrites
        bad = d/'invalid'
        bad.write_bytes(b'not ELF')
        partial = d/'partial.so'
        shutil.copy2(provider,partial)
        assert run([tool,*clear,partial,bad],ok=False).returncode
        assert partial.read_bytes() == lib.read_bytes() and bad.read_bytes() == b'not ELF'


def default_library(reference, compact, d, library, sections, run):
    env = {k:v for k,v in os.environ.items() if not k.startswith('LD_')}
    private = d/'private'
    private.mkdir()
    # Link against the same SONAME as the system zlib. Only the explicitly
    # supplied provider returns the literal below.
    library(private/'libz.so.1', 'const char *zlibVersion(void){return "private-provider";}', '-Wl,-soname,libz.so.1')
    source = d/'client.so'
    library(source, 'extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();}',
            '-Wl,-z,now,--no-as-needed', '-L'+str(private), '-l:libz.so.1')
    probe = d/'load'
    run(['cc','-x','c','-','-ldl','-o',probe], data='''
#include <dlfcn.h>
#include <stdio.h>
int main(int argc,char **argv){
    void *h=dlopen(argv[1],RTLD_NOW);
    if(!h){puts(dlerror()); return 1;}
    const char *(*f)(void)=dlsym(h,"answer");
    if(!f)return 2;
    puts(f()); return 0;
}''')
    def providers(file, enabled):
        p = run([probe,file],env=env,ok=False)
        if enabled:
            assert p.returncode == 1 and 'libz.so.1' in p.stdout, (file,p)
        else:
            assert p.returncode == 0 and p.stdout.startswith('1.'), (file,p)
        assert run([probe,file],env={**env,'LD_LIBRARY_PATH':str(private)}).stdout == 'private-provider\n'

    flags = 0x6ffffffb
    def cells(b):
        tab = next(s for s in sections(b)[2] if s[1] == 6)
        words = []
        for off in range(tab[4],tab[4]+tab[5],tab[9]):
            tag, value = struct.unpack_from('<QQ',b,off)
            if not tag:
                return words, off
            if tag == flags:
                words.append(value)
        raise AssertionError('missing DT_NULL')

    for last in ('absent',None,0,2048):
        b = bytearray(source.read_bytes())
        initial,end = cells(b)
        assert initial == [1]
        original = d/f'nodeflib-{last}.so'
        if last == 'absent':
            tab = next(s for s in sections(b)[2] if s[1] == 6)
            row = next(i for i in range(tab[4],end,16) if struct.unpack_from('<Q',b,i)[0] == flags)
            struct.pack_into('<QQ',b,row,24,0)  # DT_BIND_NOW
        elif last is not None:
            dynamic=next(s for s in sections(b)[2] if s[1]==6)
            assert end+32 <= dynamic[4]+dynamic[5]
            struct.pack_into('<QQ',b,end,flags,last)
        original.write_bytes(b)
        providers(original,last == 2048)
        for tool in (reference, compact):
            out = d/'search.so'
            out.write_bytes(b'prior')
            p = run([tool,'--no-default-lib','--output',out,original],ok=False)
            if last == 0 and tool == compact:
                assert p.returncode and out.read_bytes() == b'prior'
                continue
            assert p.returncode == 0, p.stderr
            expected = [2048] if last == 'absent' else [2049]+([] if last is None else [last])
            assert cells(out.read_bytes())[0] == expected
            providers(out,last != 0)
            os.utime(out, ns=(123456789,123456789))
            run([tool,'--no-default-lib',out])
            assert out.stat().st_mtime_ns == 123456789

    for spare in (0,5):
        packed=d/f'first-flags-{spare}.so'
        library(packed,'extern const char *zlibVersion(void); const char *answer(void){return zlibVersion();}',
                f'-Wl,-z,lazy,--spare-dynamic-tags={spare},--no-as-needed','-L'+str(private),'-l:libz.so.1')
        src=packed.read_bytes()
        entries,end=cells(src)
        owner=next(s for s in sections(src)[2] if s[1]==6)
        assert not entries and owner[4]+owner[5]==end+16*(spare+1)
        providers(packed,False)
        for tool in (reference,compact):
            out=d/'first-flags-out.so'
            args=['--no-clobber-old-sections','--no-default-lib','--output',out,packed]
            run([tool,*args])
            data=out.read_bytes()
            assert cells(data)[0]==[2048] and data[owner[4]:owner[4]+owner[5]]==src[owner[4]:owner[4]+owner[5]]
            providers(out,True)
            assert run([tool,'--print-needed',*args]).stdout=='libz.so.1\n' and out.read_bytes()==data
