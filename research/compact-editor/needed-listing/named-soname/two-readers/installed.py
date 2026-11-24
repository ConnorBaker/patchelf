"""Set SONAME on copies of installed libraries, link a client and exercise its dependency."""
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

    driver = work / 'query'
    consumer = r"""
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    if (argc == 3 && !dlopen(argv[2], RTLD_NOW)) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    void *library = dlopen(argv[1], RTLD_NOW);
    if (!library) {
        fprintf(stderr, "%s\n", dlerror());
        return 1;
    }
    const char *(*version)(void) = dlsym(library, "version");
    if (!version) return 2;
    puts(version());
    return 0;
}
"""
    subprocess.run(['cc', '-x', 'c', '-', '-o', driver, '-ldl'], input=consumer.encode(), check=True)

    def query(preload):
        args = [driver, client, provider] if preload else [driver, client]
        return subprocess.run(args, capture_output=True, env={'LC_ALL': 'C'})

    resident = query(True)
    assert resident.returncode == 0 and resident.stdout == version.encode() + b'\n', (resident.returncode, resident.stdout, resident.stderr)
    withdrawn = query(False)
    assert withdrawn.returncode != 0 and wanted + b': cannot open shared object file' in withdrawn.stderr
    python_probe = """
import ctypes, sys
provider = ctypes.CDLL(sys.argv[1])
client = ctypes.CDLL(sys.argv[2])
direct = getattr(provider, sys.argv[3])
direct.restype = client.version.restype = ctypes.c_char_p
print(direct().decode(), client.version().decode())
"""
    python_readings = subprocess.check_output(
        [sys.executable, '-c', python_probe, provider, client, symbol], env={'LC_ALL': 'C'}).decode().split()
    assert python_readings[0] == version
    return dict(source=str(src), sha256=digest(src), old=os.fsdecode(old), wanted=os.fsdecode(wanted),
                published_sha256=digest(provider), version=version, python_direct_and_client=python_readings)


if __name__ == '__main__':
    tool, zlib, zstd = map(Path, sys.argv[1:])
    results = []
    for src, symbol, version in [(zlib, 'zlibVersion', '1.3.2'), (zstd, 'ZSTD_versionString', '1.5.7')]:
        with TemporaryDirectory(prefix='patchelf-installed-soname-') as temp:
            results.append(installed(tool.resolve(), src, symbol, version, Path(temp)))
    print(json.dumps(dict(executable=digest(tool), packages=results), indent=2))
