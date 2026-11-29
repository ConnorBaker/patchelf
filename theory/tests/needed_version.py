"""Compare the ordered dependency, GNU version owner and live import on one DSO.

Compare original, dependency-only and joint Lean edits, and pinned upstream.
Both Lean operations use the same original and an empty writable pool interval.
Both providers export answer@@PACKAGE_1. Verify address equality between DT_VERNEED
and the version-needs section read by readelf; upstream explicitly updates its vn_file.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys

from needed_wire import THEORY, run, tags

OLD, NEW = 'libold.so', 'libnew.so'


# Run in a fresh process so glibc receives the requested lazy or immediate mode.
VERSIONED_BINDING = """
import ctypes as c, os, sys
ld = c.CDLL(None)
ld.dlopen.argtypes = [c.c_char_p, c.c_int]
ld.dlopen.restype = c.c_void_p
ld.dlvsym.argtypes = [c.c_void_p, c.c_char_p, c.c_char_p]
ld.dlvsym.restype = c.c_void_p
ld.dlerror.restype = c.c_char_p
h = ld.dlopen(os.fsencode(sys.argv[1]), int(sys.argv[2]))
if not h:
    raise OSError(ld.dlerror().decode())
answer = ld.dlvsym(h, b'answer', b'PACKAGE_1')
link = c.c_void_p()
assert answer and ld.dlinfo(c.c_void_p(h), 2, c.byref(link)) == 0
base = c.c_size_t.from_address(link.value).value
slot = c.c_void_p.from_address(base + int(sys.argv[3], 16))
assert (slot.value == answer) == (int(sys.argv[2]) == os.RTLD_NOW)
library = c.CDLL(None, handle=h)
"""


def upstream(work):
    source = THEORY.parent / 'src' / 'patchelf.cc'
    run('c++', '-std=c++17', '-DPAGESIZE=4096', '-DPACKAGE_STRING="upstream"',
        source, '-o', work / 'upstream')
    return work / 'upstream'


def provider(work, name, value, version):
    script = work / 'version.map'
    script.write_text(version + ' { global: answer; local: *; };\n')
    run('cc', '-shared', '-fPIC', '-nostdlib', '-Wl,-soname,' + name,
        '-Wl,--version-script=' + str(script), '-x', 'c', '-', '-o', work / name,
        input=f'int answer(void) {{ return {value}; }}'.encode())
    assert ('answer@@' + version).encode() in run('readelf', '--dyn-syms', '-W', work / name).stdout


def build(work, version="PACKAGE_1"):
    for name, answer in [(OLD, 31), (NEW, 79)]:
        provider(work, name, answer, version)
    src = work / 'original.so'
    # The exported alias supplies a resident libnew.so spelling in DT_STRTAB.
    run('cc', '-shared', '-fPIC', '-nostdlib', '-Wl,-rpath,$ORIGIN', '-x', 'c', '-',
        '-L' + str(work), '-lold', '-o', src, input=b'''extern int answer(void);
int call(void) { return answer(); } int spelling(void) __asm__("libnew.so");
int spelling(void) { return 0; }''')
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
        return dict(exit=child.returncode, value=child.stdout.decode().strip(), diagnostic=child.stderr.decode().strip().replace(str(file.parent), '<package>'))
    return dict(needed=[n.decode() for n in needed], owner=owner.decode(), normal=call({}),
                preload_old=call({'LD_PRELOAD': str(file.parent / OLD)}))


def check_added(command, work):
    src = build(work)
    out = work / 'added.so'
    result = run(command, '--print-needed', '--add-needed', NEW, '--output', out, src)
    assert result.stdout.splitlines() == [OLD.encode()]
    for old_version, new_version, value in [
        ('PACKAGE_1', 'PACKAGE_1', '79'),
        ('PACKAGE_1', 'OTHER', '31'),
        ('OTHER', 'PACKAGE_1', None),
    ]:
        provider(work, OLD, 31, old_version)
        provider(work, NEW, 79, new_version)
        observed = inspect(out)
        assert (observed['needed'], observed['owner']) == ([NEW, OLD], OLD)
        call = observed['normal']
        if value is None:
            assert call['exit'] and 'PACKAGE_1' in call['diagnostic'] and OLD in call['diagnostic']
        else:
            assert (call['exit'], call['value']) == (0, value)


def check(work):
    src = build(work)
    baseline = inspect(src)
    assert (baseline['needed'], baseline['owner'], baseline['normal']['value']) == ([OLD], OLD, '31')
    cpp = upstream(work)
    reference = work / 'reference.so'
    run(cpp, '--replace-needed', OLD, NEW, '--output', reference, src)
    ref = inspect(reference)
    assert (ref['needed'], ref['owner'], ref['normal']['value']) == ([NEW], NEW, '79')
    out, joint_file = work / 'name-only.so', work / 'joint.so'
    run('lake', 'env', 'lean', '--run', 'tests/NeededVersion.lean', src, out, joint_file, OLD, NEW, cwd=THEORY)
    lean, joint = inspect(out), inspect(joint_file)
    assert joint == ref
    assert lean['needed'] == [NEW] and lean['owner'] == OLD and lean['normal']['exit'] != 0
    assert baseline['normal']['exit'] == ref['normal']['exit'] == 0
    assert baseline['preload_old']['value'] == ref['preload_old']['value'] == '31'
    assert lean['preload_old']['exit'] != 0
    provider(work, NEW, 79, 'PACKAGE_2')
    missing = inspect(joint_file)
    assert (missing['needed'], missing['owner']) == ([NEW], NEW)
    assert all(missing[k]['exit'] != 0 and 'PACKAGE_1' in missing[k]['diagnostic']
               for k in ['normal', 'preload_old'])
    return dict(cpp_source='src/patchelf.cc', libc=os.confstr('CS_GNU_LIBC_VERSION'),
                original=baseline, dependency_only=lean, joint=joint, reference=ref,
                wrong_provider_version=missing)


if __name__ == '__main__':
    with TemporaryDirectory(prefix='elf-needed-version-') as tmp:
        if len(sys.argv) == 2:
            check_added(Path(sys.argv[1]).resolve(), Path(tmp))
        else:
            print(json.dumps(check(Path(tmp)), indent=2))
