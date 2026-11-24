"""Check the editor's complete Verdef query trace against independently walked GNU records."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'version-count'))
from cases import DEF, SHARED, U32, table
from parents import names

NATIVE = 'd160ac2ff808dd47273e18d65409895503c7b448de7ddc5756aa704ff937f3ff'
BLOB = '036ff817b4e3c8f7ba2f39bb2e200a2bb299d090'


def measure(project, library):
    data = library.read_bytes()
    start, size, count = table(data, DEF)
    lines = subprocess.check_output(['lake', 'env', 'lean', '--run', HERE/'Trace.lean', library,
                                     str(start), str(size), str(count)], cwd=project, text=True).splitlines()
    words = [line.split()[1:] for line in lines if line.startswith('word ')]
    assert all(provider == 'false' for provider, _, _ in words)
    actual_words = [(int(a), int(v)) for _, a, v in words]
    actual_reads = [tuple(map(int, line.split()[1:])) for line in lines if line.startswith('read ')]
    fields, reads = [], []
    base = start
    for row in names(library):
        reads.extend([(base+16, 4), (base, 2), (base+6, 2), (base+12, 4)])
        fields.extend(a for a, _ in row)
        reads.extend((a+4, 4) for a, _ in row)
        base += U32.unpack_from(data, base+16)[0]
    assert len(lines) == len(actual_reads) + len(actual_words)
    assert actual_words == [(a, U32.unpack_from(data, a)[0]) for a in fields]
    assert actual_reads == reads + [(a, 4) for a in fields]
    return dict(sha256=hashlib.sha256(data).hexdigest(), section_bytes=size, headers=count,
                occurrences=len(fields), cells=len(set(fields)), reads=len(actual_reads),
                distinct_reads=len(set(actual_reads)))


def main(project):
    native = project/'.lake/build/bin/patchelf'
    assert hashlib.sha256(native.read_bytes()).hexdigest() == NATIVE
    assert subprocess.check_output(['git', 'hash-object', project/'Editor/Versions.lean'], text=True).strip() == BLOB
    old = HERE.parents[4]/'editor/.lake/build/bin/patchelf-versioned'
    assert hashlib.sha256(old.read_bytes()).hexdigest() == SHARED
    fixture = runpy.run_path(str(HERE.parent/'version-law/shared-suffix.py'))
    with tempfile.TemporaryDirectory(prefix='patchelf-occurrence-trace-') as tmp:
        directory = Path(tmp)
        with contextlib.redirect_stdout(io.StringIO()):
            fixture['test'](directory, old)
        original = directory/'libfamily.so'
        output = directory/'edited.so'
        subprocess.run([native, '--set-rpath', '/some/new/library/path', '--output', output, original], check=True)
        results = {key: measure(project, file) for key, file in [('shared', original), ('edited', output)]}
        for key in ['shared','edited']:
            row = results[key]
            assert (row['headers'], row['occurrences'], row['cells'], row['reads'], row['distinct_reads']) == (10,30,14,100,68)
    for lib in ['libc.so.6', 'libm.so.6', 'libz.so.1', 'libstdc++.so.6', 'libgcc_s.so.1']:
        results[lib] = measure(project, Path('/lib/aarch64-linux-gnu')/lib)
    return results


if __name__ == '__main__':
    print(json.dumps(main(Path(sys.argv[1]).resolve()), sort_keys=True, indent=2))
