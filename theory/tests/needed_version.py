"""Compare the ordered dependency, GNU version owner and live import on one DSO.

On the AArch64 glibc host, original/derived/upstream returned 31/no call (exit 127)/79.
Preloading the old provider gave 31/no call (exit 127)/31 on those same files.
Both providers export answer@@PACKAGE_1. Verify address equality between DT_VERNEED
and the version-needs section read by readelf; upstream explicitly updates its vn_file.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import runpy
import subprocess
import sys

from needed_wire import THEORY, run, tags

OLD, NEW = 'libold.so', 'libnew.so'


def build(work):
    version = work / 'version.map'
    version.write_text('PACKAGE_1 { global: answer; local: *; };\n')
    for name, answer in [(OLD, 31), (NEW, 79)]:
        run('cc', '-shared', '-fPIC', '-nostdlib', '-Wl,-soname,' + name,
            '-Wl,--version-script=' + str(version), '-x', 'c', '-', '-o', work / name,
            input=f'int answer(void) {{ return {answer}; }}'.encode())
    src = work / 'original.so'
    # The exported alias supplies a resident libnew.so spelling in DT_STRTAB.
    run('cc', '-shared', '-fPIC', '-nostdlib', '-Wl,-rpath,$ORIGIN', '-x', 'c', '-',
        '-L' + str(work), '-lold', '-o', src, input=b'''extern int answer(void);
int call(void) { return answer(); } int spelling(void) __asm__("libnew.so");
int spelling(void) { return 0; }''')
    for p in [work / OLD, work / NEW]:
        assert b'answer@@PACKAGE_1' in run('readelf', '--dyn-syms', '-W', p).stdout
    return src


def inspect(file):
    needed, _ = tags(file)
    versions = run('readelf', '-VW', file).stdout
    addr = re.search(rb'Version needs section[^\n]*\n Addr: (0x[0-9a-f]+)', versions)[1]
    operand = re.search(rb'\(VERNEED\)\s+(0x[0-9a-f]+)', run('readelf', '-dW', file).stdout)[1]
    assert int(addr, 16) == int(operand, 16)
    owner, = re.findall(rb'File: (\S+)', versions)
    assert b'Name: PACKAGE_1' in versions and b'answer@PACKAGE_1' in run('readelf', '--dyn-syms', '-W', file).stdout
    def call(extra):
        child = subprocess.run([sys.executable, '-c', 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())', file],
                               capture_output=True, env={'PATH': os.defpath, 'LC_ALL': 'C', **extra})
        return dict(exit=child.returncode, value=child.stdout.decode().strip(), diagnostic=child.stderr.decode().strip())
    return dict(needed=[n.decode() for n in needed], owner=owner.decode(), normal=call({}),
                preload_old=call({'LD_PRELOAD': str(file.parent / OLD)}))


def check(work):
    src = build(work)
    baseline = inspect(src)
    assert (baseline['needed'], baseline['owner'], baseline['normal']['value']) == ([OLD], OLD, '31')
    spec = runpy.run_path(str(THEORY.parent / 'research/denotation/package-binding/fixed/replay.py'))
    cpp = spec['upstream'](work)
    reference = work / 'reference.so'
    run(cpp, '--replace-needed', OLD, NEW, '--output', reference, src)
    ref = inspect(reference)
    assert (ref['needed'], ref['owner'], ref['normal']['value']) == ([NEW], NEW, '79')
    out = work / 'derived.so'
    run('lake', 'env', 'lean', '--run', 'tests/Needed.lean', src, out, OLD, NEW, cwd=THEORY)
    lean = inspect(out)
    assert lean['needed'] == [NEW] and lean['owner'] == OLD and lean['normal']['exit'] != 0
    assert baseline['normal']['exit'] == ref['normal']['exit'] == 0
    assert baseline['preload_old']['value'] == ref['preload_old']['value'] == '31'
    assert lean['preload_old']['exit'] != 0
    return dict(upstream=spec['UPSTREAM'], libc=os.confstr('CS_GNU_LIBC_VERSION'),
                original=baseline, derived=lean, reference=ref)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='elf-needed-version-') as tmp:
        print(json.dumps(check(Path(tmp)), indent=2))
