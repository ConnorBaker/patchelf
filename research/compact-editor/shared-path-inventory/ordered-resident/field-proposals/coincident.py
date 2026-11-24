"""Compare fixed, shared name ownership with the originally linked GNU package."""
import hashlib
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import aliases
from packages import build, decode, new, old, process


def sections(path):
    data = path.read_bytes()
    start, = struct.unpack_from('<Q', data, 40)
    stride, count = struct.unpack_from('<HH', data, 58)
    return [struct.unpack_from('<IIQQQQIIQQ', data, start + stride * i)
            for i in range(count)]


def observe(exe, option, path):
    return subprocess.run([exe, option, path], capture_output=True, check=True, text=True)


def static_rows(path):
    return observe('readelf', '-sW', path).stdout.split("Symbol table '.symtab'", 1)[1]


def check(editor, root):
    source = build(root, 'version')
    folder = source.parent
    aliases.check(folder, editor)
    alias = folder / 'version-alias.so'
    raw, rows, dynamic, version = decode(alias)
    static = next(section for section in sections(alias) if section[1] == 2)
    assert static[4] == version[4] + 4 == rows['version'][1]
    assert static[6] == version[6] == dynamic[6]
    assert static[5] == 24
    name, info, other, index, value, size = struct.unpack_from('<IBBHQQ', alias.read_bytes(), static[4])
    assert name == rows['version'][0] and info == 16 and other == index == 0 and value and size
    starts = {word: [i for i in range(len(raw)) if raw.startswith(word.encode() + b'\0', i)]
              for word in (old, new)}
    assert starts[old] and starts[new] and set(starts[old]).isdisjoint(starts[new])

    output = folder / 'regular-edited.so'
    subprocess.run([editor, '--replace-needed', old, new, '--output', output, source], check=True)
    assert process(source) == process(alias) == [17, 1, 1, 1, 1]
    assert process(output) == [53, 1, 1, 1, 1]
    symtab = next(section for section in sections(source) if section[1] == 2)
    assert symtab[4] >= version[4] + version[5]
    for section in (symtab, sections(source)[symtab[6]]):
        start, length = section[4:6]
        assert source.read_bytes()[start:start + length] == output.read_bytes()[start:start + length]
    original_symbols = observe('nm', '-an', source)
    assert original_symbols.stdout == observe('nm', '-an', output).stdout
    assert ' call\n' in original_symbols.stdout and ' seen_version\n' in original_symbols.stdout
    assert static_rows(source) == static_rows(output)

    diagnostic = folder / 'two-words.so'
    changed = bytearray(alias.read_bytes())
    for role, width in [('needed', 8), ('version', 4)]:
        start = rows[role][1]
        changed[start:start + width] = output.read_bytes()[start:start + width]
    diagnostic.write_bytes(changed)
    assert process(diagnostic) == [53, 1, 1, 1, 1]
    for file, spelling in [(alias, old), (diagnostic, new)]:
        assert static_rows(file).rstrip().endswith('UND ' + spelling)
        assert 'File: ' + spelling in observe('readelf', '-VW', file).stdout
        result = observe('nm', '-an', file)
        assert not result.stdout and 'no symbols' in result.stderr
    print('original / alias SHA256', *(hashlib.sha256(file.read_bytes()).hexdigest() for file in (source, alias)))
    print('common offset and pool ordinal', static[4], static[6], 'available starts', starts)
    print('alias row zero', name, hex(info), other, index, hex(value), hex(size))
    print('actual replacement numeric indices', {k: decode(output)[1][k][0] for k in ('needed', 'version')})
    print('original, normal relocation, two-word diagnostic', *(process(file) for file in (source, output, diagnostic)))


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='patchelf-coincident-') as directory:
        check(str(Path(sys.argv[1]).resolve()), Path(directory))
