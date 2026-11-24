"""Exercise raw POSIX search directories and each editor's actual output and loaded provider."""
import os
import subprocess
import sys
import tempfile
from pathlib import Path


def command(*argv, source=None, pass_fds=()):
    env = {k: v for k, v in os.environ.items() if k not in ('LD_LIBRARY_PATH', 'LD_PRELOAD', 'PATCHELF_DEBUG')}
    return subprocess.run(argv, input=source, env=env, capture_output=True, pass_fds=pass_fds)


def package(tmp, tools):
    first = tmp/'first-plain'
    last = tmp/'second'
    name = 'libraw-pkg.so'
    for path, value in ((first, 17), (last, 41)):
        path.mkdir()
        command('cc', '-shared', '-fPIC', '-Wl,-soname,'+name, '-x', 'c', '-', '-o', path/name,
                source=f'int package(void) {{ return {value}; }}'.encode()).check_returncode()
    original = tmp/'guest'
    command('cc','-x','c','-','-x','none','-L'+str(last),'-lraw-pkg',f'-Wl,-rpath,{first}:{last}',
            '-o',original,source=b'#include <stdio.h>\nextern int package(void); int main(void){printf("%d\\n",package());}').check_returncode()
    binary, provider = original.read_bytes(), (first/name).read_bytes()
    plain = os.fsencode(first)
    raw = plain[:-1]+b'\xff'
    dest = tmp/'edited'
    marker = b'output sentinel'
    def reads(path):
        p = command(path)
        return p.returncode, p.stdout

    for spelling in (plain, raw):
        if spelling == raw:
            os.rename(plain,raw)
        file = spelling+b'/'+name.encode()
        original.write_bytes(binary.replace(plain,spelling))
        assert binary.count(plain) == 1
        for case in ('native','wrong-class','wrong-machine','missing','short','permission'):
            with open(file,'wb') as p:
                bits = bytearray(provider)
                if case == 'wrong-class': bits[4]=3-bits[4]
                if case == 'wrong-machine': bits[18:20]=b'\xff\x7f'
                p.write(bits[:9] if case == 'short' else bits)
            if case == 'missing': os.unlink(file)
            if case == 'permission': os.chmod(file,0)
            before = reads(original)
            if case != 'short':
                expected = b'17\n' if case == 'native' or case == 'permission' and os.getuid()==0 else b'41\n'
                assert before == (0,expected),(case,before)
            outcomes=[]
            emitted=[]
            for i,tool in enumerate(tools):
                dest.write_bytes(marker)
                p = command(tool,'--shrink-rpath','--output',dest,original)
                outcomes.append((p.returncode,p.stdout,p.stderr))
                emitted.append((dest.read_bytes(),dest.stat().st_mode))
                if i == 1 and spelling == raw:
                    assert p.returncode and b'not UTF-8' in p.stderr and dest.read_bytes()==marker
                elif case == 'short' or (case == 'permission' and os.getuid()!=0):
                    assert p.returncode and dest.read_bytes()==marker, (case,i,p.stderr)
                    if i>=2:
                        assert (b'missing ELF header' if case=='short' else b'ermission denied') in p.stderr
                else:
                    assert p.returncode==0 and not p.stdout and not p.stderr,(case,i,p.stderr)
                    dest.chmod(0o755)
                    chosen = os.fsencode(last) if case in ('wrong-class','wrong-machine','missing') else spelling
                    if case=='wrong-class' and i==0: chosen=spelling
                    pr=command(tool,'--print-rpath',dest)
                    assert (pr.returncode,pr.stdout)==(0,chosen+b'\n'),(case,i,pr.stdout)
                    assert reads(dest)==((127,b'') if case=='wrong-class' and i==0 else before)
            if spelling == plain: assert outcomes[1]==outcomes[2] and emitted[1]==emitted[2], (case,outcomes)
            assert all(item==outcomes[2] for item in outcomes[3:]) and all(item==emitted[2] for item in emitted[3:])
            if case=='permission': os.chmod(file,0o644)
        # Prior ENOENT, then an existing malformed provider, then the genuine second provider.
        Path(os.fsdecode(file)).write_bytes(b'ELF')
        staged=tmp/'ordered'
        path=os.fsencode(tmp/'absent')+b':'+spelling+b':'+os.fsencode(last)
        command(tools[0],'--set-rpath',path,'--output',staged,original).check_returncode()
        for i,tool in enumerate(tools):
            dest.write_bytes(marker)
            p=command(tool,'--shrink-rpath','--output',dest,staged)
            if i==0:
                assert p.returncode==0 and command(tool,'--print-rpath',dest).stdout==os.fsencode(last)+b'\n'
            else:
                assert p.returncode and dest.read_bytes()==marker
                assert (b'not UTF-8' if i==1 and spelling==raw else b'missing ELF header') in p.stderr
        # The kernel reports size zero for an open pipe despite providing a complete header.
        for i,tool in enumerate(tools[1:]):
            rd, wr=os.pipe()
            try:
                os.write(wr,provider[:52])
                assert os.fstat(rd).st_size==0
                os.unlink(file)
                os.symlink(f'/proc/self/fd/{rd}',file)
                dest.write_bytes(marker)
                p=command(tool,'--shrink-rpath','--output',dest,original,pass_fds=(rd,))
                if spelling==raw and i==0:
                    assert p.returncode and b'not UTF-8' in p.stderr and dest.read_bytes()==marker
                else:
                    assert p.returncode==0 and command(tool,'--print-rpath',dest).stdout==spelling+b'\n'
            finally:
                os.close(rd)
                os.close(wr)
        os.unlink(file)
        Path(os.fsdecode(file)).write_bytes(provider)


if __name__=='__main__':
    with tempfile.TemporaryDirectory(prefix='check-raw-shrink-') as w:
        package(Path(w),[Path(a).resolve() for a in sys.argv[1:]])
    print('Two-provider package, public path, process, error ordering and refused destination passed.')
