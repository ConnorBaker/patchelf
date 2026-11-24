"""Compare three patchelf commands using unmodified auditwheel 6.8.2 and GNU/Linux."""
import base64
import csv
import hashlib
import importlib.metadata
import io
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


def command(args, **kwargs):
    return subprocess.run(args, capture_output=True, text=True, **kwargs)


def build_wheel(root, donor, arch):
    oldlib = 'librelocanswer.so.1'
    library = donor / oldlib
    donor.mkdir()
    command(['cc', '-fuse-ld=bfd', '-fPIC', '-shared', '-Wl,-soname,' + oldlib, '-o', library,
             '-x', 'c', '-'], input='int relocanswer(void){return 73;}', check=True)
    engine = root / 'engine.so'
    command(['cc', '-fPIC', '-shared', '-x', 'c', '-', '-x', 'none', '-Wl,--no-as-needed',
             library, '-Wl,-rpath,' + str(donor), '-o', engine],
            input='extern int relocanswer(void); int answer(void){return relocanswer();}', check=True)
    tag = 'py3-none-linux_' + arch
    dist = 'relocprobe-1.0.dist-info/'
    contents = {
        'relocprobe/engine.so': engine.read_bytes(),
        'relocprobe/__init__.py': b"import ctypes, pathlib\nanswer=ctypes.CDLL(str(pathlib.Path(__file__).with_name('engine.so'))).answer\n",
        dist + 'METADATA': b'Metadata-Version: 2.1\nName: relocprobe\nVersion: 1.0\n',
        dist + 'WHEEL': ('Wheel-Version: 1.0\nGenerator: package-version-check\nRoot-Is-Purelib: false\nTag: ' + tag + '\n').encode(),
    }
    wheel = root / ('relocprobe-1.0-' + tag + '.whl')
    with ZipFile(wheel, 'w') as out:
        record = io.StringIO()
        rows = csv.writer(record, lineterminator='\n')
        for name, data in sorted(contents.items()):
            out.writestr(name, data)
            checksum = base64.urlsafe_b64encode(hashlib.sha256(data).digest()).rstrip(b'=').decode()
            rows.writerow([name, 'sha256=' + checksum, len(data)])
        rows.writerow([dist + 'RECORD', '', ''])
        out.writestr(dist + 'RECORD', record.getvalue())
    return wheel


def load(site):
    return command([sys.executable, '-B', '-c', 'import relocprobe; print(relocprobe.answer())'],
                   cwd='/', env={'PATH': os.defpath, 'PYTHONPATH': str(site), 'LC_ALL': 'C'})


def check(root, reference, baseline, candidate):
    assert importlib.metadata.version('auditwheel') == '6.8.2'
    arch = platform.machine()
    donor = root / 'donor'
    original = build_wheel(root, donor, arch)
    wheels = {'original': original}
    results = {}
    for label, editor in [('reference', reference), ('baseline', baseline), ('candidate', candidate)]:
        path = root / label
        path.mkdir()
        (path / 'patchelf').symlink_to(editor)
        dest = path / 'wheels'
        env = dict(os.environ, PATH=str(path) + os.pathsep + os.defpath)
        out = command([sys.executable, '-m', 'auditwheel', 'repair', '--plat', 'manylinux_2_39_' + arch,
                       '-w', dest, original], env=env)
        results[label] = {'repair': out.returncode, 'version': command([editor, '--version'], check=True).stdout}
        if label == 'baseline':
            assert out.returncode == 1 and 'requires patchelf >= 0.14.5' in out.stderr and not list(dest.glob('*.whl'))
        else:
            assert out.returncode == 0, out.stderr
            wheels[label], = dest.glob('*.whl')
    for label, wheel in wheels.items():
        site = root / ('site-' + label)
        command([sys.executable, '-m', 'pip', 'install', '--no-deps', '--no-index', '--no-compile',
                 '--target', site, wheel], check=True)
        assert load(site).stdout == '73\n'
        site.rename(root / ('moved-' + label))
    donor.rename(root / 'withdrawn-original')
    for label in wheels:
        site = root / ('moved-' + label)
        first = load(site)
        if label == 'original':
            assert first.returncode == 1 and 'librelocanswer.so.1' in first.stderr
            continue
        assert first.returncode == 0 and first.stdout == '73\n', first.stderr
        engine = site / 'relocprobe/engine.so'
        lib, = (site / 'relocprobe.libs').iterdir()
        needed = command([reference, '--print-needed', engine], check=True).stdout.splitlines()
        rpath = command([reference, '--print-rpath', engine], check=True).stdout.strip()
        soname = command([reference, '--print-soname', lib], check=True).stdout.strip()
        assert lib.name == soname and soname in needed and 'librelocanswer.so.1' not in needed
        assert rpath == '$ORIGIN/../relocprobe.libs'
        lib.rename(root / ('withdrawn-' + label))
        second = load(site)
        assert second.returncode == 1 and lib.name in second.stderr
        results[label].update(needed=needed, rpath=rpath, soname=soname, imported=int(first.stdout),
                              withdrawal=second.returncode)
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    with TemporaryDirectory(prefix='patchelf-auditwheel-') as workspace:
        check(Path(workspace), *(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
