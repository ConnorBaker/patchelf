"""Set SONAME on copies of installed libraries, link a client and exercise its dependency."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def installed(tool, src, symbol, version, work):
    provider = work / 'provider'
    printed = work / 'printed'
    client = work / 'client.so'
    shutil.copy2(src, provider)
    provider.chmod(0o755)
    old = subprocess.check_output([tool, '--print-soname', src]).rstrip(b'\n')
    wanted = b'librelocated-' + old
    os.utime(provider, ns=(10**9, 10**9))
    subprocess.run([tool, '--set-soname', old, provider], check=True)
    assert provider.stat().st_mtime_ns == 10**9 and digest(provider) == digest(src)
    subprocess.run([tool, '--set-soname', wanted, provider], check=True)
    stdout = subprocess.check_output([tool, '--print-soname', '--set-soname', wanted,
                                      '--output', printed, src])
    assert stdout == old + b'\n' and digest(provider) == digest(printed)
    assert subprocess.check_output([tool, '--print-soname', provider]) == wanted + b'\n'
    source = f'extern const char *{symbol}(void); const char *version(void) {{ return {symbol}(); }}'
    subprocess.run(['cc', '-x', 'c', '-', '-x', 'none', '-shared', '-fPIC', '-nostdlib',
                    '-o', client, provider], input=source.encode(), check=True)
    assert subprocess.check_output([tool, '--print-needed', client]) == wanted + b'\n'
    assert b'[' + wanted + b']' in subprocess.check_output(['readelf', '-dW', client])

    def query(preload):
        cmd = [sys.executable, __file__, 'version', client]
        if preload:
            cmd.append(provider)
        return subprocess.run(cmd, capture_output=True, env={'PATH': os.environ['PATH'], 'LC_ALL': 'C'})

    resident = query(True)
    assert resident.returncode == 0 and resident.stdout == version.encode() + b'\n', (resident.returncode, resident.stdout, resident.stderr)
    withdrawn = query(False)
    assert withdrawn.returncode != 0 and wanted + b': cannot open shared object file' in withdrawn.stderr
    return dict(source=str(src), sha256=digest(src), old=os.fsdecode(old), wanted=os.fsdecode(wanted),
                published_sha256=digest(provider), version=version)


if __name__ == '__main__' and sys.argv[1] == 'version':
    if len(sys.argv) == 4:
        provider = ctypes.CDLL(sys.argv[3])
    version = ctypes.CDLL(sys.argv[2]).version
    version.restype = ctypes.c_char_p
    print(version().decode())
elif __name__ == '__main__':
    tool, zlib, zstd = map(Path, sys.argv[1:])
    results = []
    for src, symbol, version in [(zlib, 'zlibVersion', '1.3.2'), (zstd, 'ZSTD_versionString', '1.5.7')]:
        with TemporaryDirectory(prefix='patchelf-installed-soname-') as temp:
            results.append(installed(tool.resolve(), src, symbol, version, Path(temp)))
    print(json.dumps(dict(executable=digest(tool), packages=results), indent=2))
