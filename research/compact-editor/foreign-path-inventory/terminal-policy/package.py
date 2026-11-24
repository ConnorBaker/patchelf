"""Compare ordinary missing-RUNPATH edits on a versioned glibc package and its live DEBUG slot."""
import json
import os
import platform
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory


def run(*args, env=None):
    env = dict(os.environ if env is None else env)
    env.pop('LD_PRELOAD', None)
    return subprocess.run(args, env=env, capture_output=True)


def output(*args):
    ret = run(*args)
    ret.check_returncode()
    return ret.stdout


def tables(bits):
    h = struct.unpack_from('<16sHHIQQQIHHHHHH', bits)
    ph = [struct.unpack_from('<II6Q', bits, h[5]+i*h[9]) for i in range(h[10])]
    dyn, = [p for p in ph if p[0] == 2]
    ss = [struct.unpack_from('<II4QII2Q', bits, h[6]+i*h[11]) for i in range(h[12])]
    rows = list(struct.iter_unpack('<QQ', bits[dyn[2]:dyn[2]+dyn[5]]))
    stop = next(i for i, (tag, _) in enumerate(rows) if not tag)
    return dyn, ss, rows[:stop+1]


def fixture(work, watch, positional=False):
    src, guest, lib = work/'main.c', work/'guest', work/'providers'
    src.write_text('#include <stdint.h>\n#include <stdio.h>\nextern const volatile uintptr_t watch;\n'
                   'extern int supply(void);\nint main(void){printf("%d %d\\n",supply(),watch!=0);}\n')
    def link(offset):
        output('cc', '-fuse-ld=bfd', '-fPIE', '-pie', src, '-Wl,--export-dynamic,-z,norelro,--spare-dynamic-tags=6',
               '-Wl,--defsym,watch=_DYNAMIC+'+str(offset), '-L'+str(lib), '-lterminal', '-o', guest)
    link(8)
    _, _, original = tables(guest.read_bytes())
    debug = next(i for i, row in enumerate(original) if row[0] == 21)
    offset = 16*({'debug': debug, 'terminal':len(original)-1, 'free':len(original)+2}[watch])+8
    link(offset)
    bits = bytearray(guest.read_bytes())
    dyn, ss, active = tables(bits)
    assert active == original
    di = next(i for i,s in enumerate(ss) if s[1] == 6)
    found = 0
    for sym in [s for s in ss if s[1] in (2,11)]:
        for pos in range(sym[4],sym[4]+sym[5],24):
            name, info, other, _, value, _ = struct.unpack_from('<IBBHQQ',bits,pos)
            if not bits.startswith(b'watch\0',ss[sym[6]][4]+name): continue
            assert value == dyn[3]+offset
            struct.pack_into('<IBBHQQ',bits,pos,name,info&0xf0|1,other,di,value,8)
            found += 1
    assert found
    stop = dyn[2]+16*(len(active)-1)
    # A trailing positional flag belongs to the old terminator. A chosen
    # nonzero dormant value distinguishes copying NULL from zero-filling it.
    if positional:
        struct.pack_into('<QQ',bits,stop,0x6ffffdfd,0)
        stop += 16
    struct.pack_into('<4Q',bits,stop,0,133,77,99)
    guest.write_bytes(bits)
    return guest


def package(base, candidate, work):
    lib = work/'providers'
    lib.mkdir()
    version, c = work/'package.map', work/'supply.c'
    version.write_text('VERSION_1 { global: supply; local: *; };')
    c.write_text('int supply(void){return 37;}')
    output('cc','-shared','-fPIC',c,'-Wl,-soname,libterminal.so','-Wl,--version-script='+str(version),'-o',lib/'libterminal.so')
    env = {'LC_ALL':'C','PATH':os.environ['PATH']}
    wanted = '$ORIGIN/providers'
    receipt = []
    for watch, positional in [('debug',False),('terminal',False),('free',False),('debug',True)]:
        src = fixture(work,watch,positional)
        original = tables(src.read_bytes())[2]
        answer = run(src,env=dict(env,LD_LIBRARY_PATH=str(lib)))
        assert answer.returncode == 0 and answer.stdout == (b'37 0\n' if watch=='free' else b'37 1\n')
        assert run(src,env=env).returncode == 127
        for tool in [base,candidate]:
            expected = watch == 'free' or tool == candidate and watch == 'debug' and not positional
            files = []
            for query in ([],['--print-rpath','--print-needed']):
                out = work/'result'
                out.write_bytes(b'sentinel')
                ret = run(tool,*query,'--set-rpath',wanted,'--output',out,src,env=env)
                assert (ret.returncode == 0) == expected, (watch,positional,ret)
                expected_stdout = ((b'\n' + (output(tool,'--print-needed',src) if expected else b'')) if query else b'')
                assert ret.stdout == expected_stdout,(ret,expected_stdout)
                if not expected:
                    assert out.read_bytes() == b'sentinel'
                    continue
                files.append(out.read_bytes()); out.chmod(0o755)
                assert output(tool,'--print-rpath',out) == wanted.encode()+b'\n'
                assert output(tool,'--print-needed',out)==output(tool,'--print-needed',src)==b'libterminal.so\nlibc.so.6\n'
                assert output('readelf','--version-info',out).split(b'Version needs section')[1].split(b'Version: 1')[1:] == output('readelf','--version-info',src).split(b'Version needs section')[1].split(b'Version: 1')[1:]
                rows = tables(out.read_bytes())[2]
                keep = lambda rs:[(tag,v) for tag,v in rs if tag not in (5,10,29)]
                assert keep(rows)==keep(original) and rows[-1]==(0,133)
                assert rows[-2 if watch=='debug' else 0][0]==29
                loaded = run(out,env=env)
                assert loaded.returncode == 0 and loaded.stdout == answer.stdout
                provider=lib/'libterminal.so'; withdrawn=lib/'held'
                provider.rename(withdrawn)
                try: assert run(out,env=env).returncode==127
                finally: withdrawn.rename(provider)
            assert len(set(files))<=1
            if watch=='debug' and not positional and tool==candidate:
                for args, tag in [(['--add-rpath'],29),(['--force-rpath','--set-rpath'],15)]:
                    output(tool,*args,wanted,'--output',out,src)
                    assert tables(out.read_bytes())[2][-2][0]==tag and run(out,env=env).stdout==answer.stdout
            receipt.append([watch,positional,'baseline' if tool==base else 'candidate',expected,answer.stdout.decode().strip(),ret.stderr.decode().strip()])
    return receipt


if __name__=='__main__':
    assert platform.machine() in ('aarch64','x86_64') and platform.libc_ver()[0]=='glibc'
    with TemporaryDirectory(prefix='terminal-path-package-') as d:
        print(json.dumps(package(*(Path(t).resolve() for t in sys.argv[1:]),Path(d)),indent=2))
