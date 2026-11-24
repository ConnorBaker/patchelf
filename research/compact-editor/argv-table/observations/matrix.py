#!/usr/bin/env python3
"""Capture public byte arguments, package calls and publication for one editor."""
import argparse
import gzip
import hashlib
import json
import os
import shutil
import stat
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURE = HERE.parent.parent / 'plain-output/gnu-packages/fixtures.sh'
APP, SECOND, OBJECT, RAW = b'app', b'second', b'object.o', b'-app-\xff'
NEED = b'liboutput-example.so.1'
LIB = b'lib/' + NEED
OLD, NEW, BYTE = b'$ORIGIN/lib', b'$ORIGIN/other', b'$ORIGIN/dir-\xff'
PRINT, SET, ADD = b'--print-rpath', b'--set-rpath', b'--add-rpath'
ABI, PRINTABI = b'--set-os-abi', b'--print-os-abi'
OUTPUT, RENAME, REPLACE = b'--output', b'--rename-dynamic-symbols', b'--replace-needed'
VERSION, HELP = b'--version', b'--help'
RAWDEST = b'-output-\xff'
WATCH = [APP, SECOND, OBJECT, RAW, LIB, b'out', b'first-out', b'frozen', RAWDEST]
STAMP = 946684800_000000000


def cases():
    return {
        'empty': [], 'help': [HELP], 'short-help': [b'-h'], 'version': [VERSION],
        'help-before-version': [HELP, VERSION], 'version-before-help': [VERSION, HELP],
        'help-before-missing-operand': [HELP, SET], 'name-before-help': [b'missing', HELP],
        'response-error-before-help': [SET, b'@missing', HELP],
        'help-before-response-error': [HELP, SET, b'@missing'],
        'map-error-before-version': [RENAME, b'missing.map', VERSION],
        'invalid-map-before-help': [RENAME, b'duplicate.map', HELP],
        'good-map-before-help': [RENAME, b'identity.map', HELP],
        'invalid-page-before-version': [b'--page-size', b'0', VERSION],
        'info-before-end-conflict': [b'--force-rpath', b'--build-resolution-cache', HELP],
        'option-as-operand': [SET, HELP, APP], 'missing-unary': [APP, SET],
        'missing-binary': [APP, REPLACE], 'missing-second': [APP, REPLACE, NEED],
        'dash-unknown-is-filename': [b'--unknown'], 'double-dash-token': [b'--', RAW],
        'empty-filename': [b''], 'invalid-filename': [PRINT, RAW],
        'set-override': [SET, OLD, SET, NEW, PRINT, APP],
        'set-override-reversed': [APP, SET, NEW, SET, OLD, PRINT],
        'add-override': [ADD, b'/first', ADD, b'/last', APP],
        'set-add-conflict': [PRINT, SET, NEW, ADD, BYTE, OUTPUT, b'frozen', APP],
        'force-cache-conflict': [PRINT, b'--force-rpath', b'--build-resolution-cache', APP],
        'clear-then-set-stack': [b'--clear-execstack', b'--set-execstack', b'--print-execstack', APP],
        'set-then-clear-stack': [b'--set-execstack', b'--clear-execstack', b'--print-execstack', APP],
        'duplicate-print': [b'--print-needed', APP, b'--print-needed'],
        'duplicate-add': [b'--add-needed', NEED, b'--add-needed', NEED, APP],
        'remove-then-add': [b'--remove-needed', NEED, b'--add-needed', NEED, APP],
        'add-then-remove': [b'--add-needed', NEED, b'--remove-needed', NEED, APP],
        'replace-override': [REPLACE, NEED, b'first.so', REPLACE, NEED, b'last.so', APP],
        'replace-order-reversed': [REPLACE, NEED, b'last.so', REPLACE, NEED, b'first.so', APP],
        'replace-literal-at': [REPLACE, NEED, b'@replacement', APP],
        'rename-identity': [RENAME, b'identity.map', LIB],
        'rename-identity-byte-path': [RENAME, b'-map-\xff', LIB],
        'rename-miss': [RENAME, b'miss.map', LIB],
        'two-map-error': [RENAME, b'identity.map', RENAME, b'identity.map', LIB],
        'response-same-as-direct': [SET, b'@path-\xff', APP],
        'direct-byte-path': [SET, BYTE, APP], 'response-empty': [SET, b'@empty', APP],
        'direct-empty': [SET, b'', APP], 'leading-dash-operand': [SET, b'-lib', APP],
        'raw-destination': [OUTPUT, RAWDEST, ABI, b'Linux', RAW],
        'response-destination': [OUTPUT, b'@output-name', ABI, b'Linux', RAW],
        'repeat-output': [OUTPUT, b'first-out', OUTPUT, b'out', APP],
        'explicit-copy': [OUTPUT, b'out', APP],
        'readonly-identity': [RENAME, b'identity.map', b'frozen'],
        'readonly-miss': [RENAME, b'miss.map', b'frozen'],
        'print-then-refusal': [PRINTABI, ABI, b'nonexistent', OUTPUT, b'first-out', APP],
        'print-before-missing-file': [PRINT, APP, b'missing'],
        'missing-file-before-print': [PRINT, b'missing', APP],
        'multi-abi-first': [ABI, b'Linux', PRINTABI, APP, OBJECT],
        'multi-abi-last': [ABI, b'Linux', PRINTABI, OBJECT, APP],
        'multi-valid-files-one-readonly': [ABI, b'Linux', PRINTABI, APP, b'frozen'],
        'multi-output-guard': [PRINT, OUTPUT, b'first-out', APP, b'missing'],
        'multi-empty-output': [OUTPUT, b'', ABI, b'Linux', APP, SECOND],
        'repeat-input': [PRINTABI, ABI, b'Linux', APP, APP],
        'page-prefix': [b'--page-size', b'+65536tail', PRINT, APP],
        'empty-output-no-input': [OUTPUT, b''],
        'response-missing-beats-cardinality': [OUTPUT, b'@missing', APP, SECOND],
        'set-empty-first': [SET, b'', LIB], 'add-empty-first': [ADD, b'', LIB],
        'remove-and-set': [b'--remove-rpath', SET, NEW, APP],
        'shrink-literal-at': [b'--allowed-rpath-prefixes', b'@missing', b'--shrink-rpath', APP],
    }


def sha(data):
    return hashlib.sha256(data).hexdigest()


def capture(cmd, cwd, *, program=None):
    env = {**os.environ, 'LC_ALL': 'C'}
    for key in ['LD_LIBRARY_PATH', 'PATCHELF_DEBUG']:
        env.pop(key, None)
    result = subprocess.run(cmd, cwd=cwd, capture_output=True, umask=0o027, env=env, executable=program)
    return [result.returncode, result.stdout.hex(), result.stderr.hex()]


def state(p):
    if not p.exists():
        return None
    s = p.stat()
    return (s.st_ino, s.st_mtime_ns, sha(p.read_bytes()), stat.S_IMODE(s.st_mode))


def prepare(w, fixtures):
    for directory in [b'lib', b'other', b'dir-\xff', b'-lib']:
        p = w / os.fsdecode(directory)
        p.mkdir()
        shutil.copy2(fixtures / ('dso.full' if directory == b'lib' else 'alternative.so'), p / os.fsdecode(NEED))
    for dest in [APP, SECOND, RAW]:
        shutil.copy2(fixtures/'app.full', w/os.fsdecode(dest))
    shutil.copy2(fixtures/'object.o', w/'object.o')
    shutil.copy2(fixtures/'dso.full', w/'frozen')
    (w/'frozen').chmod(0o555)
    for dest, value in [(b'first-out', b'sentinel\n'), (RAWDEST, b'sentinel\n'),
                        (b'path-\xff', BYTE), (b'output-name', RAWDEST), (b'empty', b''),
                        (b'identity.map', b'relocationValue relocationValue\n'),
                        (b'-map-\xff', b'relocationValue relocationValue\n'),
                        (b'duplicate.map', b'relocationValue keep\nrelocationValue again\n'),
                        (b'miss.map', b'missingValue missingValue\n')]:
        (w/os.fsdecode(dest)).write_bytes(value)
    for name in WATCH:
        path = w/os.fsdecode(name)
        if path.exists():
            os.utime(path, ns=(STAMP, STAMP))


def output_state(before, after):
    if after is None:
        return 'absent'
    inode, time, digest, mode = after
    return [digest, oct(mode), before is not None and before[0] == inode,
            before is None or before[1] != time]


def run(exe, reader):
    with tempfile.TemporaryDirectory(prefix='patchelf-byte-argv-') as scratch:
        root = Path(scratch)
        fixtures, w = root/'fixtures', root/'active'
        fixtures.mkdir()
        subprocess.run(['sh', FIXTURE], cwd=fixtures, check=True)
        subprocess.run(['cc', '-shared', '-fPIC', '-fuse-ld=bfd', '-Wl,-soname,' + os.fsdecode(NEED),
                        '-x', 'c', '-', '-o', 'alternative.so'], cwd=fixtures,
                       input=b'int relocationValue(void){return 91;}\n', check=True)
        rows = {}
        for name, args in cases().items():
            w.mkdir()
            prepare(w, fixtures)
            files = {k.decode('ascii','backslashreplace'): w/os.fsdecode(k) for k in WATCH}
            before = {k: state(p) for k,p in files.items()}
            observed = capture([b'patchelf', *args], w, program=exe)
            effects = {k: output_state(before[k], state(p)) for k,p in files.items()}
            readers, guests = {}, {}
            for k,p in files.items():
                now = state(p)
                if now is None or (k != 'app' and before[k] and before[k][:3] == now[:3]):
                    continue
                data = p.read_bytes()
                if data[:4] != b'\x7fELF' or data[16:18] not in (b'\x02\0',b'\x03\0'):
                    continue
                path = os.fsencode(p.relative_to(w))
                readers[k] = capture([b'patchelf', PRINTABI, PRINT, b'--print-needed', b'--print-execstack', path], w, program=reader)
                if b'provider %d\n\0' in data and os.access(p, os.X_OK):
                    guests[k] = capture([b'./' + path], w)
            rows[name] = {'argv': [s.hex() for s in args], 'command': observed, 'files': effects,
                          'reader': readers, 'guest': guests}
            shutil.rmtree(w)
        return {'editor': sha(exe.read_bytes()), 'common_reader': sha(reader.read_bytes()),
                'fixtures': {n:sha((fixtures/n).read_bytes()) for n in ['app.full','dso.full','object.o','alternative.so']},
                'cases': rows}


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('editor', type=Path)
    ap.add_argument('common_cpp_reader', type=Path)
    ap.add_argument('receipt', type=Path)
    opts = ap.parse_args()
    report = run(opts.editor.resolve(), opts.common_cpp_reader.resolve())
    opts.receipt.write_bytes(gzip.compress(json.dumps(report, sort_keys=True).encode(), mtime=0))
    print(report['editor'], len(report['cases']), opts.receipt)
