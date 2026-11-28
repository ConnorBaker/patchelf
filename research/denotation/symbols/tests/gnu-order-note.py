"""Compare broad rename on nominal and mapped PT_NOTE payloads surrounding the GNU bucket count."""
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

def fixture(repo, relative):
    commit = 'c9fd3eb18e6f80794bb052197c54d45add799529'
    data = subprocess.check_output(['git', '-C', repo, 'show', f'{commit}:{relative}'])
    scope = {'__name__': 'fixture', '__file__': str(repo/relative)}
    exec(compile(data, scope['__file__'], 'exec'), scope)
    return scope


def exercise(work, repo, tool, mode):
    version = 'research/production-cli-parity/runtime-path-stop/version-symbol-association/export-reader.py'
    fixture(repo, version)['main'](work, [])
    b = Path('provider.so').read_bytes()
    tables = 'research/denotation/symbols/tests/ordinal-version-worlds.py'
    programs, sections = fixture(repo, tables)['directories'](b)
    note, = (s for s in sections if s[1] == 7)
    gnu, = (s for s in sections if s[1] == 0x6ffffff6)
    stack, = (i for i, p in enumerate(programs) if p[0] == 0x6474e551)
    assert gnu[4] - note[4] == gnu[3] - note[3] == 40 and b[gnu[4]] == 3
    pht, = struct.unpack_from('<Q', b, 32)
    Path('names').write_text('api dpi\nV1 V2\nV2 V1\n')
    for detached in (False, True):
        for size in (40, 41):
            data = bytearray(b)
            origin = len(data) if detached else note[4]
            if detached:
                data.extend(data[note[4]:note[4]+size])
            struct.pack_into('<II6Q', data, pht + 56*stack, 4, 4, origin, note[3], note[3], size, size, 4)
            Path('source').write_bytes(data)
            Path('output').write_bytes(b'sentinel')
            edit = subprocess.run([tool, '--rename-dynamic-symbols', 'names', '--output', 'output', 'source'],
                                  capture_output=True)
            admit = size == 40 or mode == 'old' or (mode == 'ordered' and detached)
            assert (edit.returncode == 0) == admit, (size, detached, edit.stderr)
            out = Path('output').read_bytes()
            if not admit:
                assert out == b'sentinel'
            else:
                assert out[origin:origin+size] == data[origin:origin+size]
                assert out[note[4]:note[4]+40] == data[note[4]:note[4]+40]
                assert out[gnu[4]] == (3 if mode == 'old' else 1)
            print(f'{mode} detached={detached} size={size} exit={edit.returncode}')

if __name__ == '__main__':
    mode, tool = sys.argv[1:]
    assert mode in ('old', 'ordered', 'final')
    repo = Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],text=True).strip())
    tool = Path(tool).resolve()
    with TemporaryDirectory(prefix='elf-gnu-note-') as work:
        exercise(work,repo,tool,mode)
