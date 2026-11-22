"""Compare ordinary search-path edits on three runnable layouts of one DSO."""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
dynamic = runpy.run_path(str(HERE.parents[2] / 'check-soname-suffix.py'))['dynamic']
OBSERVE = HERE.parent / 'observe.py'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def effect(path):
    output = subprocess.check_output([sys.executable, '-IS', OBSERVE, path], text=True, timeout=10)
    init, fini = map(int, output.split())
    return [init, fini]


SELECTED = '1c02bc1a2362f6d6af0de094bce1b7c07e9cd2b78dd2c7ce35f25ae788736f85'
CHECKED = '11e7dc080443b3e363b898a710c58d9652cc1a5e30ca5f3ca790bc0c4557e7d7'


def compare(source, upstream, selected, work, expected=SELECTED):
    data = source.read_bytes()
    assert digest(source) == '3bdcfbc862a540e9d7befebd6f723970c9ea5a4c55a85a66e0e380401f024bce'
    assert digest(selected) == expected
    assert digest(upstream) == '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    addresses = {}
    for line in subprocess.check_output(['readelf', '-sW', source], text=True).splitlines():
        fields = line.split()
        if len(fields) == 8 and fields[-1] in ('init_order', 'same_order', 'reverse_order'):
            assert fields[2:5] == ['16', 'OBJECT', 'LOCAL']
            addresses[fields[-1]] = int(fields[1], 16)
    assert set(addresses) == {'init_order', 'same_order', 'reverse_order'}
    rows, _, _ = dynamic(data)
    assert rows(25)[1] == addresses['init_order'] and rows(27)[1] == 16
    reports = {}
    for name, address in addresses.items():
        src = work / f'{name}.so'
        original = bytearray(data)
        struct.pack_into('<Q', original, rows(25)[2], address)
        src.write_bytes(original)
        original_hash = digest(src)
        original_effect = [121 if name == 'reverse_order' else 112, 212]
        assert effect(src) == original_effect
        cases = {}
        for size, text in [('short', '$ORIGIN/lib'), ('grow', '$ORIGIN/' + 'v' * 256)]:
            for editor, binary in [('upstream', upstream), ('selected', selected)]:
                dest = work / f'{name}-{size}-{editor}.so'
                subprocess.run([binary, '--force-rpath', '--set-rpath', text, '--output', dest, src],
                               capture_output=True, check=True, timeout=45)
                assert digest(src) == original_hash
                actual_rows, spelling, _ = dynamic(dest.read_bytes())
                assert spelling(15) == text and actual_rows(27)[1] == 16
                by_name = size == 'grow' and editor == 'upstream'
                assert actual_rows(25)[1] == (addresses['init_order'] if by_name else address)
                actual_effect = effect(dest)
                assert actual_effect == ([112, 212] if by_name else original_effect)
                cases[f'{size}-{editor}'] = dict(sha256=digest(dest), init_array=actual_rows(25)[1],
                                                  load_and_close=actual_effect)
        reports[name] = dict(source=original_hash, init_array=address, load_and_close=original_effect, cases=cases)
    assert len({r['cases']['grow-upstream']['sha256'] for r in reports.values()}) == 1
    return reports


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checked-chooser', action='store_true', help='verify the 78a56f803 executable instead')
    parser.add_argument('--source', type=Path, help='use an already built original')
    for key in ('upstream', 'selected'):
        parser.add_argument('--' + key, type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-named-init-') as tmp:
        work = Path(tmp)
        source = args.source
        if source is None:
            fixture = runpy.run_path(str(HERE.parent / 'replay.py'))['fixture']
            subprocess.run(['gcc', '-fPIC', '-O0', '-fno-stack-protector', '-fvisibility=hidden',
                            '-fno-asynchronous-unwind-tables', '-c', HERE.parent / 'consumer.c',
                            '-o', work / 'fixture.o'], check=True)
            source = fixture(work)
        results = compare(source.resolve(), args.upstream.resolve(), args.selected.resolve(), work,
                          CHECKED if args.checked_chooser else SELECTED)
    print(json.dumps(results, indent=2))
