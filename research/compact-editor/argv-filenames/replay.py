"""Exercise public ordered filenames using private copies of installed zlib and libm."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def exec_(tool, args, where):
    res = subprocess.run([tool, *args], cwd=where, capture_output=True, env={'PATH': os.defpath, 'LC_ALL': 'C'})
    return res.returncode, res.stdout, res.stderr


def same(results):
    assert results['upstream'] == results['candidate'], results


def run(root, cpp, original, candidate, zlib, libm):
    bins = dict(upstream=cpp, selected=original, candidate=candidate)
    summary = {'inputs': {str(f): hashlib.sha256(f.read_bytes()).hexdigest() for f in (zlib, libm)},
               'versions': {}, 'cases': {}}
    raw = b'-provider-\xff.so'
    missing = b'-missing-\xfe.so'
    for label, tool in bins.items():
        where = root / label
        where.mkdir()
        for name in (b'-provider.so', b'--', raw):
            shutil.copyfile(zlib, os.fsencode(where) + b'/' + name)
        shutil.copyfile(libm, where / 'ordinary.so')
        summary['versions'][label] = exec_(tool, ['--version'], where)[1].decode().strip()

    def record(name, args):
        outs = {k: exec_(t, args, root / k) for k, t in bins.items()}
        summary['cases'][name] = {k: [r, o.hex(), e.hex()] for k, (r, o, e) in outs.items()}
        return outs

    for opt in ('--set-interpreter', '--interpreter', '--page-size', '--set-os-abi', '--set-soname',
                '--allowed-rpath-prefixes', '--set-rpath', '--add-rpath', '--add-needed', '--remove-needed',
                '--clear-symbol-version', '--output', '--rename-dynamic-symbols', '--replace-needed'):
        obs = record('incomplete ' + opt, ['--print-soname', '-provider.so', opt])
        same(obs)
        diagnostic = b'missing argument(s)' if opt == '--replace-needed' else b'missing argument'
        assert obs['candidate'] == (1, b'', b'patchelf: ' + diagnostic + b'\n')
    same(record('replace single operand', ['--replace-needed', '--help']))
    for name, args, wanted in [
        ('ordinary before dash', ['ordinary.so', '--print-soname', '-provider.so'], b'libm.so.6\nlibz.so.1\n'),
        ('raw before ordinary', ['--print-soname', raw, 'ordinary.so'], b'libz.so.1\nlibm.so.6\n'),
        ('dash alone', ['-provider.so'], b''),
        ('literal double dash', ['--', '--print-soname', raw], b'libz.so.1\nlibz.so.1\n'),
        ('repeated occurrence', ['-provider.so', '--print-soname', '-provider.so'], b'libz.so.1\nlibz.so.1\n'),
    ]:
        obs = record(name, args)
        same(obs)
        assert obs['candidate'] == (0, wanted, b'')
    for name, args, stdout in [
        ('missing first', ['--print-soname', missing, '-provider.so'], b''),
        ('missing after print', ['--print-soname', '-provider.so', missing, 'ordinary.so'], b'libz.so.1\n'),
        ('missing text after print', ['--print-soname', '-provider.so', '-absent.so'], b'libz.so.1\n'),
    ]:
        obs = record(name, args)
        same(obs)
        assert obs['candidate'][0:2] == (1, stdout)
        assert (missing if 'text' not in name else b'-absent.so') in obs['candidate'][2]

    for flag in ('--help', '-h', '--version'):
        for args in ([missing, flag, '--set-rpath'], [flag, missing]):
            obs = record('info ' + repr(args), args)
            for label, tool in bins.items():
                assert obs[label] == exec_(tool, [flag], root / label)
    same(record('option-looking operand', ['--set-rpath', '--help']))
    for label in bins:
        (root / label / 'destination').write_bytes(b'untouched')
    obs = record('output arity', ['--output', 'destination', '-provider.so', missing])
    same(obs)
    assert obs['candidate'] == (1, b'', b'patchelf: --output option only allowed with single input file\n')
    assert all((root / label / 'destination').read_bytes() == b'untouched' for label in bins)

    wanted = '$ORIGIN/private'
    obs = record('published before later missing', ['--print-soname', '--force-rpath', '--set-rpath', wanted,
                                                    '-provider.so', missing, 'ordinary.so'])
    same(obs)
    assert obs['candidate'][0:2] == (1, b'libz.so.1\n')
    for label, tool in bins.items():
        site = root / label
        old = exec_(cpp, ['--print-rpath', zlib], site)[1]
        assert exec_(cpp, ['--print-rpath', './-provider.so'], site)[1] == (
            old if label == 'selected' else wanted.encode() + b'\n')
        assert (site / 'ordinary.so').read_bytes() == libm.read_bytes()
        zread = 'import ctypes,sys; z=ctypes.CDLL(sys.argv[1]); z.zlibVersion.restype=ctypes.c_char_p; print(z.zlibVersion().decode())'
        loaded = exec_(sys.executable, ['-c', zread, str(site / '-provider.so')], site)
        assert loaded == exec_(sys.executable, ['-c', zread, str(zlib)], site) and loaded[0] == 0
        summary.setdefault('load', {})[label] = loaded[1].decode().strip()
    for label in bins:
        (root / label / '--').unlink()
    obs = record('absent literal double dash', ['--', '--print-soname', 'ordinary.so'])
    same(obs)
    assert obs['candidate'] == (1, b'', b"patchelf: getting info about '--': No such file or directory\n")
    return summary


if __name__ == '__main__':
    with TemporaryDirectory(prefix='public-argv-filename-') as work:
        print(json.dumps(run(Path(work), *(Path(arg).resolve(strict=True) for arg in sys.argv[1:])), indent=2))
