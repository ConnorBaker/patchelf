"""Probe shrink and cache against the same files, then run a fresh linked main."""
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'editor/tests'))
from resolution_note import MAIN


def run(*argv, source=None):
    env = {k:v for k,v in os.environ.items() if k not in ('LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG')}
    return subprocess.run(argv, input=source, capture_output=True, env=env)


def check(tools, work):
    real, lib = work/'real', 'libraw-probe.so'
    real.mkdir()
    assert run('cc','-shared','-fPIC','-Wl,-soname,'+lib,'-x','c','-','-o',real/lib,
               source=b'int package_version(void){return 31;}').returncode == 0
    provider = (real/lib).read_bytes()
    for case in ('raw','native','relative','wrong-machine','wrong-class','wrong-data','wrong-both','different-endian-machine','missing','short','not-directory'):
        first = work/(case+'-first')
        if case == 'not-directory':
            first.write_bytes(b'not a directory')
        else:
            first.mkdir()
        if case not in ('not-directory','missing'):
            bits = bytearray(provider)
            if case == 'wrong-machine': bits[18:20] = b'\x03\0'
            if case in ('wrong-class','wrong-both'): bits[4] = 1
            if case in ('wrong-data','wrong-both','different-endian-machine'): bits[5] = 2
            if case == 'different-endian-machine': bits[18:20] = bits[18:20][::-1]
            (first/lib).write_bytes(bits[:7] if case == 'short' else bits)
        src = work/('guest-'+case)
        relative = '$ORIGIN/no-such-dir:' if case=='relative' else ''
        assert run('cc','-x','c','-','-x','none','-L'+str(real),'-Wl,--no-as-needed','-lraw-probe',
                   f'-Wl,-rpath,{relative}{first}:{real}','-o',src,source=MAIN.encode()).returncode == 0
        a,b = os.fsencode(first),os.fsencode(real)
        if case == 'raw':
            wire = src.read_bytes()
            assert wire.count(a) == 1
            os.rename(a,a[:-1]+b'\xff')
            src.write_bytes(wire.replace(a,a[:-1]+b'\xff'))
            a = a[:-1]+b'\xff'
        before = run(src)
        assert before.returncode == (127 if case in ('short','wrong-data') else 0),(case,before.returncode,before.stderr)
        for idx,tool in enumerate(tools):
            dst = work/f'out-{idx}'
            dst.write_bytes(b'sentinel')
            shrink = run(tool,'--shrink-rpath','--output',dst,src)
            if case in ('not-directory','short') or (idx != 0 and case == 'raw'):
                assert shrink.returncode and dst.read_bytes() == b'sentinel',shrink.stderr
            else:
                assert shrink.returncode == 0,shrink.stderr
                expected = (relative.encode()+a if case in ('raw','native','relative') or
                            (idx < 2 and case in ('wrong-class','wrong-both')) or
                            (idx < 3 and case=='wrong-data') else b)
                path_read = run(tool,'--print-rpath',dst).stdout
                assert path_read == expected+b'\n',(case,idx,path_read,expected)
                dst.chmod(0o755)
                app = run(dst)
                assert (app.returncode,app.stdout) == ((127,b'') if (case in ('wrong-class','wrong-both') and idx < 2) or (case=='wrong-data' and idx<3) else (0,b'provider 31\n'))
            cache = run(tool,'--build-resolution-cache','--output',dst,src)
            assert cache.returncode == 0,cache.stderr
            dst.chmod(0o755)
            app = run(dst)
            desc = (('?' if case=='not-directory' else '=').encode()+a+
                    (b'' if case=='not-directory' else b'/'+lib.encode())+b':' if case!='missing' else b'')
            if relative: desc = b'?'+relative[:-1].encode()+b':'+desc
            row = lib.encode()+b'\0'+desc+b'='+b+b'/'+lib.encode()+b'\0'
            if case in ('short','wrong-data'):
                assert row in dst.read_bytes() and app.returncode == 127
            else:
                note, answer = app.stdout.splitlines()
                assert app.returncode == 0 and answer == b'provider 31'
                assert row in bytes.fromhex(note.removeprefix(b'cache ').decode())
        if case == 'wrong-machine':
            bad = work/'first-readable-only'
            assert run(tools[0],'--set-rpath',a,'--output',bad,src).returncode == 0
            bad.chmod(0o755)
            assert run(bad).returncode == 127

    # A previous ENOENT changes upstream's handling of the next malformed file.
    src, out = work/'errno-source',work/'errno-output'
    path = f'{work}/missing-first:{work}/short-first:{real}'
    assert run(tools[0],'--set-rpath',path,'--output',src,work/'guest-short').returncode == 0
    assert run(tools[0],'--shrink-rpath','--output',out,src).returncode == 0
    assert run(tools[0],'--print-rpath',out).stdout == os.fsencode(real)+b'\n'
    out.write_bytes(b'sentinel')
    for tool in tools[1:]:
        assert run(tool,'--shrink-rpath','--output',out,src).returncode and out.read_bytes() == b'sentinel'


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-raw-provider-') as tmp:
        check([Path(p).resolve() for p in sys.argv[1:]],Path(tmp))
    print('Shrink, cache, callable providers and error ordering matched the registered AArch64 cases.')
