"""Compare a placement with every start of a live string across its destination."""
import argparse
import json
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PARENT = runpy.run_path(str(HERE.parent / 'missing-spelling.py'))
READ = runpy.run_path(str(HERE.parents[1] / 'controls.py'))['strings']
NEEDED, RUNPATH = PARENT['NEEDED_WORD'], PARENT['PATH_WORD']
NAME = b'libother.so:x'
REPLACEMENTS = ['--replace-needed', 'libboth.so', 'libboth.so:x',
                '--replace-needed', 'libother.so', 'libother.so:x']


def retained(data):
    """The first NEEDED in each view is requested. The other entries are retained."""
    linked, runtime = READ(data)
    assert linked[0][0] == runtime[0][0] == 1
    return linked[1:], runtime[1:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    entry = parser.add_mutually_exclusive_group()
    entry.add_argument('--registered', type=Path, help='Native FileRun package entry')
    entry.add_argument('--lean', type=Path, help='Run FileRun using the active LEAN_PATH')
    args = parser.parse_args()
    repo = Path(subprocess.check_output(
        ['git', '-C', HERE, 'rev-parse', '--show-toplevel'], text=True).strip())
    with TemporaryDirectory(prefix='patchelf-first-nul-') as temporary:
        work = Path(temporary)
        PARENT['fixtures'](repo, work)
        original = (work / 'strict').read_bytes()
        assert PARENT['digest'](original) == 'cafaa73a5d3e47bf517cd02c33cf955c2646dd782b135c8371af8b3283a4cc06'
        _, rows, labels = PARENT['CACHE']['sections'](original)
        section = rows[labels.index(b'.dynamic')]
        linked = rows[section[6]]
        index = 456
        start = linked[4] + index
        assert index + len(NAME) < linked[5]
        assert original[start:start + len(NAME) + 1] == bytes(len(NAME) + 1)
        source, output = work / 'source', work / 'result'
        cases = [('original', 200, b'')]
        cases += [(f'offset-{delta}', index + delta, b'') for delta in range(len(NAME) + 2)]
        cases += [('equal-suffix', index + len(NAME) - 2, b':x'),
                  ('different-suffix', index + len(NAME) - 2, b':y')]
        for label, path, suffix in cases:
            src = bytearray(original)
            if suffix:
                at = start + len(NAME) - len(suffix)
                src[at:at + len(suffix)] = suffix
            struct.pack_into('<Q', src, RUNPATH, path)
            source.write_bytes(src)
            PARENT['loader'](source)
            expected = bytearray(src)
            expected[start:start + len(NAME) + 1] = NAME + b'\0'
            struct.pack_into('<Q', expected, NEEDED, index)
            output.write_bytes(expected)
            PARENT['loader'](output)
            assert PARENT['BASE']['first_needed'](expected) == (b'libboth.so:x', NAME)
            agrees = retained(src) == retained(expected)
            assert agrees == (label in ('original', 'equal-suffix') or path >= index + len(NAME))
            linked_paths = [next(name.decode() for tag, name in retained(data)[0] if tag == 29)
                            for data in (src, expected)]
            receipt = dict(case=label, source=PARENT['digest'](src), linked_paths=linked_paths,
                           placement_preserves_reads=agrees, proposed=PARENT['digest'](expected))
            if args.lean or args.registered:
                output.write_bytes(b'sentinel')
                prior = output.stat()
                runner = [args.registered] if args.registered else [args.lean, '--run', HERE.parents[2] / 'FileRun.lean']
                cmd = [*runner, '25:47', '25:50',
                       '--', *REPLACEMENTS, '--output', output, source]
                result = subprocess.run(cmd, text=True, capture_output=True)
                assert source.read_bytes() == src and result.stdout == ''
                final = output.read_bytes()
                receipt.update(exit=result.returncode, stderr=result.stderr.strip())
                if result.returncode == 0:
                    assert not result.stderr
                    assert retained(src) == retained(final)
                    assert PARENT['BASE']['first_needed'](final) == (b'libboth.so:x', NAME)
                    assert (src[NEEDED], src[RUNPATH]) == (final[NEEDED], final[RUNPATH])
                    PARENT['loader'](output)
                    receipt.update(same_proposal=final == expected, actual=PARENT['digest'](final))
                else:
                    assert result.returncode == 1 and result.stderr
                    assert final == b'sentinel' and output.stat().st_mtime_ns == prior.st_mtime_ns
            print(json.dumps(receipt, separators=(',', ':')), flush=True)


if __name__ == '__main__':
    main()
