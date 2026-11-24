"""Run an ELF that uses the old interpreter's bytes, and its ordinary package neighbor."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import replay
import terminal_eof

OLD = Path('/nix/store/cjcj20n6xa0hs5cd0adwx47g058c6z72-glibc-2.42-67/lib/ld-linux-aarch64.so.1')
KEY = OLD.parents[1].name.split('-')[0].encode()
RPATH = '$ORIGIN/lib'
FLAGS = ['-no-pie', '-fuse-ld=bfd', '-Wl,-z,norelro,-z,noseparate-code,-z,max-page-size=65536,--build-id=none',
         '-Wl,--dynamic-linker='+str(OLD)]
ENV = {'PATH': '/usr/bin:/bin', 'LC_ALL': 'C'}
PAGES = (4096, 8192, 16384, 32768, 65536)


def digest(b):
    return hashlib.sha256(b).hexdigest()


def test(d, tools, scanner):
    lib = d/'lib'
    lib.mkdir()
    loader = d/'ld'
    shutil.copy2(OLD, loader)
    (lib/'libc.so.6').symlink_to(OLD.with_name('libc.so.6'))
    source = d/'app'
    provider = lib/'libordinary-provider.so'

    def run(*argv, env=ENV, ok=True):
        p = subprocess.run(argv, cwd=d, env=env, capture_output=True, check=ok)
        if ok:
            assert not p.stderr, p.stderr
        return p

    def scan(f):
        got = run(scanner, f, OLD.parents[1].name, '11111111111111111111111111111111-absent').stdout.splitlines()
        assert got in ([], [KEY])
        return bool(got)

    run('cc','-shared','-fPIC','-nostdlib','-Wl,-soname,'+provider.name,'-x','c','-o',provider,
        (HERE/'provider.c'))
    env = dict(ENV, LD_LIBRARY_PATH=str(lib))
    result = {}
    for sub in (False, True):
        (d/'app.c').write_bytes((HERE/('watch.c' if sub else 'app.c')).read_bytes())
        run('cc', *FLAGS, 'app.c', *(['owner.S'] if sub else []), '-Llib', '-lordinary-provider', '-o', source)
        b = source.read_bytes()
        e = replay.ELF(b)
        assert e.inspect()['paths'] == [] and e.body('.interp') == os.fsencode(OLD)+b'\0'
        assert b.count(KEY)==1 and scan(source)
        pos = len(b'/nix/store/')
        va = e.named['.interp'][3]+pos
        assert all(e.mapped(va,len(KEY),p)==KEY for p in PAGES)
        if not sub:
            (d/'owner.S').write_text(f'.global retained_hash\n.type retained_hash, %object\n'
                                     f'.set retained_hash, {va}\n.size retained_hash, 32\n'
                                     '.section .note.GNU-stack,"",%progbits\n')
        else:
            assert any(f'{va:016x}    32 OBJECT  GLOBAL DEFAULT  ABS retained_hash' in l
                       for l in run('readelf','-Ws',source).stdout.decode().splitlines())
        expect = b'37 '+KEY+b'\n' if sub else b'37\n'
        assert run(source,env=env).stdout==expect
        assert run(source,ok=False).returncode==127
        images = {}
        for name, tool in tools.items():
            out, printed = d/'edited', d/'with-print'
            opts = ['--set-interpreter',loader,'--set-rpath',RPATH]
            assert run(tool,'--page-size','4096',*opts,'--output',out,source).stdout==b''
            assert run(tool,'--page-size','4096','--print-interpreter','--print-rpath',*opts,
                       '--output',printed,source).stdout==os.fsencode(OLD)+b'\n\n'
            assert out.read_bytes()==printed.read_bytes()
            images[name]=out.read_bytes()
        for module, name, writer in [(terminal_eof,'terminal',terminal_eof.terminal), (replay,'prefix',replay.translate)]:
            module.INTERP, module.RUNPATH = str(loader), RPATH
            images[name] = writer(e)
            assert images[name] is not None
        rows={}
        for name,data in images.items():
            out=d/'edited'
            out.write_bytes(data);out.chmod(0o755)
            oe = replay.ELF(data)
            assert oe.body('.interp')==os.fsencode(loader)+b'\0'
            p, = [p for p in oe.ps if p[0]==3]
            assert data[p[2]:p[2]+p[5]]==oe.body('.interp') and oe.mapped(p[3],p[5],4096)==oe.body('.interp')
            selected=tools['selected']
            assert run(selected,'--print-interpreter','--print-rpath',out).stdout==os.fsencode(loader)+b'\n'+RPATH.encode()+b'\n'
            moved=d/'moved'
            moved.mkdir()
            out.rename(moved/'app');lib.rename(moved/'lib')
            out=moved/'app'
            output=run(out).stdout
            as_guest = output == expect
            has_ref=scan(out)
            assert int(has_ref)==data.count(KEY)
            if sub and name=='cpp':
                assert output==b'37 '+bytes(32)+b'\n'
            else:
                assert as_guest
            assert has_ref==(name in ('terminal','prefix') or (sub and name in tools and name!='cpp'))
            lp=moved/'lib'/provider.name
            lp.rename(moved/'lib/withdrawn')
            missing=run(out,ok=False)
            assert missing.returncode==127 and os.fsencode(provider.name) in missing.stderr
            (moved/'lib/withdrawn').rename(lp)
            loader.rename(d/'withdrawn-loader')
            try:
                run(out)
            except FileNotFoundError:
                pass
            else:
                raise AssertionError('kernel used a different loader')
            (d/'withdrawn-loader').rename(loader)
            rows[name]=dict(sha256=digest(data),size=len(data),stdout_hex=output.hex(),same_guest=as_guest,
                            nar_hash=has_ref,old_key_file_offset=data.find(KEY),provider_withdrawn=missing.returncode)
            (moved/'lib').rename(lib);out.unlink();moved.rmdir()
        result['subscriber' if sub else 'plain']=dict(source=digest(b),size=len(b),key_va=va,key_offset=b.index(KEY),
                                                       old_stdout=expect.decode(),loads=[p for p in e.ps if p[0]==1],rows=rows)
    return result


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cpp',type=Path)
    parser.add_argument('selected',type=Path)
    parser.add_argument('scanner',type=Path)
    parser.add_argument('--candidate',type=Path,help='also require a new public command to honor both package cases')
    a=parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    tools={k:v.resolve() for k,v in vars(a).items() if k!='scanner' and v}
    with tempfile.TemporaryDirectory(prefix='interp-hash-') as temp:
        d=Path(temp)
        print(json.dumps(dict(inputs={str(x):digest(x.read_bytes()) for x in [OLD,OLD.with_name('libc.so.6'),a.scanner.resolve(),
                              HERE.parent/'replay.py',HERE.parent/'terminal_eof.py',*tools.values()]},
                              alias=str(d/'ld'),page=os.sysconf('SC_PAGE_SIZE'),cases=test(d,tools,a.scanner.resolve())),indent=2))
