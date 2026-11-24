"""Recreate the ordinary package tests from three authenticated Ubuntu packages."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile

here = Path(__file__).resolve().parent
packages = {
    '4067522fbffe22672e4cf683bfc32e4a304bc872cf76f10049ab36d1a9eedb91': 'distro',
    'd821b41fc59cb4978ecd53bc83e5c964ac15d305c8d2ac4c8a35aebe55010fb9': 'guest',
    '4c7889ac104dc4ccce8703e830ff38f2db3bca40b18ca17d1bf710b6d67dce3a': 'cross',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(editor, debs, upstream, optimistic):
    with tempfile.TemporaryDirectory(prefix='strip-package-run.') as tmp:
        d = Path(tmp)
        seen = set()
        for pkg in debs:
            dest = packages[digest(pkg)]
            sp.run(['dpkg-deb', '-x', pkg, d / dest], check=True)
            seen.add(dest)
        assert seen == set(packages.values())
        def output(*cmd): return sp.check_output(cmd, cwd=d)
        def case(name, **options):
            sp.run([sys.executable, here / name, editor], cwd=d, env=dict(os.environ, **options), check=True)
        for link in ['lib', 'lib64']:
            (d / 'guest' / link).symlink_to('usr/' + link)
        output('gcc', '-O2', '-Wl,-z,max-page-size=4096,-rpath,$ORIGIN/lib', here / 'native-input.c', '-o', 'independent')
        output('gcc', '-fPIE', '-pie', '-Wl,-z,max-page-size=4096,-rpath,$ORIGIN/lib,-T,' + str(here / 'field.ld') +
               ',--defsym,saved=_DYNAMIC+152', here / 'field.c', '-o', 'field')
        parts = ['$ORIGIN/lib']
        while len(':'.join(parts)) < 8192:
            parts.append(f'$ORIGIN/../plugins/plugin-{len(parts)-1:04d}/lib')
        wanted = ':'.join(parts)
        assert len(wanted) == 8201
        src = d / 'distro/usr/bin/gzip'
        case('amd64.py', CHECK_CURSOR='1')
        case('arm64.py')
        for flag in [[], ['--print-rpath'], ['--print-interpreter']]:
            dest = d / 'guarded'; dest.write_bytes(b'old destination')
            r = sp.run([editor, *flag, '--no-clobber-old-sections', '--set-rpath', wanted, '--output', dest, src],
                       cwd=d, capture_output=True)
            assert (r.returncode, r.stderr, r.stdout) == (1, b'patchelf: main program debugger slot needs its startup mapping\n',
                                                        output(editor, *flag, src) if flag else b'')
            assert dest.read_bytes() == b'old destination'
        shared = d / 'shared'
        output(editor, '--set-rpath', 'libc.so.6', '--output', shared, src)
        assert output(editor, '--print-rpath', shared) == b'libc.so.6\n'
        case('amd64.py', CHECK_CURSOR='1', KEEP='1', GZIP_SOURCE=str(shared))
        separate = d / 'separate'
        output(editor, '--set-rpath', '$ORIGIN/s', '--output', separate, src)
        case('amd64.py', CHECK_CURSOR='1', KEEP='1', GZIP_SOURCE=str(separate), RETIRED='$ORIGIN/s')
        for flag in [[], ['--print-rpath']]:
            field = d / 'field'; out = d / 'field.out'
            assert output(editor, *flag, '--set-rpath', wanted, '--output', out, field) == (b'$ORIGIN/lib\n' if flag else b'')
            assert output(editor, '--print-rpath', out) == wanted.encode() + b'\n'
            assert output(out) == output(field) == b'48 17\n'
            print('field', flag, digest(field), digest(out), '48 17')
        if upstream:
            for flag in [[], ['--print-rpath']]:
                assert output(upstream, *flag, '--set-rpath', wanted, '--output', out, field) == (b'$ORIGIN/lib\n' if flag else b'')
                assert output(upstream, '--print-rpath', out) == wanted.encode()+b'\n'
                assert output(out) == b'184 17\n'
                print('upstream field', flag, digest(out), '184 17')
        if optimistic:
            out.write_bytes(b'old destination')
            r = sp.run([optimistic, '--set-rpath', wanted, '--output', out, field], capture_output=True)
            assert r.returncode and b'pool placement changes observed storage' in r.stderr
            assert out.read_bytes() == b'old destination'
            print('pre-fallback', r.stderr.decode().strip())
        print('editor', digest(editor))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('editor', type=Path)
    parser.add_argument('debs', type=Path, nargs=3)
    parser.add_argument("--upstream", type=Path)
    parser.add_argument("--optimistic", type=Path)
    args = parser.parse_args()
    run(args.editor.resolve(), [p.resolve() for p in args.debs], args.upstream and args.upstream.resolve(),
        args.optimistic and args.optimistic.resolve())
