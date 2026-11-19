#!/bin/sh -e
# Exercise the production CLI's filesystem-dependent shrink selection.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import hashlib, os, pathlib, shutil, struct, subprocess, tempfile

binary = os.path.abspath(os.environ['PATCHELF_BIN'])
oracle = os.environ.get('PATCHELF_C_BIN')
if oracle and not os.path.isfile(oracle):
    oracle = None
if oracle:
    oracle = os.path.abspath(oracle)

with tempfile.TemporaryDirectory(prefix='patchelf-shrink-') as work:
    root = pathlib.Path(work)
    def library(directory, name='liba.so', machine=62, endian='<', cls=2, data=None):
        directory.mkdir(parents=True, exist_ok=True)
        header = bytearray(52)
        header[:7] = b'\x7fELF' + bytes([cls, 1 if endian == '<' else 2, 1])
        header[18:20] = struct.pack(endian+'H', machine)
        (directory/name).write_bytes(header if data is None else data)
        return str(directory)

    def fixture(path, rpath, needed, alias=False):
        strings = bytearray(b'\0')
        def text(s):
            off = len(strings)
            strings.extend(s.encode()+b'\0')
            return off
        pathoff = text(rpath)
        dyn = [(5, 768), (10, 0)] + [(1, text(n)) for n in needed]
        if alias:
            dyn.append((14, pathoff))
        dyn += [(15, pathoff), (0, 0)]
        dyn[1] = (10, len(strings))
        assert len(strings) < 768
        dynamic = b''.join(struct.pack('<QQ', *d) for d in dyn)
        shstr = b'\0.shstrtab\0.dynstr\0.dynamic\0'
        image = bytearray(2304)
        image[:64] = struct.pack('<16sHHIQQQIHHHHHH',
            b'\x7fELF\2\1\1'+b'\0'*9, 3, 62, 1, 0, 64, 2048, 0, 64, 56, 2, 64, 4, 1)
        image[64:120] = struct.pack('<IIQQQQQQ', 1, 7, 0, 0, 0, len(image), len(image), 4096)
        image[120:176] = struct.pack('<IIQQQQQQ', 2, 6, 1536, 1536, 1536, len(dynamic), len(dynamic), 8)
        image[512:512+len(shstr)] = shstr
        image[768:768+len(strings)] = strings
        image[1536:1536+len(dynamic)] = dynamic
        def section(i, name, typ, flags, offset, size, link, align, entsize):
            image[2048+i*64:2112+i*64] = struct.pack('<IIQQQQIIQQ', name, typ, flags,
                offset if flags else 0, offset, size, link, 0, align, entsize)
        section(1, 1, 3, 0, 512, len(shstr), 0, 1, 0)
        section(2, 11, 3, 2, 768, len(strings), 0, 1, 0)
        section(3, 19, 6, 3, 1536, len(dynamic), 2, 8, 16)
        path.write_bytes(image)

    a = library(root/'a')
    duplicate = library(root/'duplicate')
    b = library(root/'b', 'libb.so')
    wrong = library(root/'wrong', machine=183)
    elf32 = library(root/'elf32', cls=1)
    foreign_numeric = library(root/'foreign-numeric', endian='>')
    # EI_DATA alone is ignored by upstream's candidate reader.
    foreign_wire_dir = root/'foreign-wire'
    foreign_wire = library(foreign_wire_dir)
    wire = bytearray((foreign_wire_dir/'liba.so').read_bytes()); wire[5] = 2
    (foreign_wire_dir/'liba.so').write_bytes(wire)
    empty = root/'empty'; empty.mkdir()
    missing = str(root/'absent')
    bad = library(root/'bad', data=b'not ELF')
    notdir = root/'notdir'; notdir.write_text('file')
    cases = [
        ('providers', f'{empty}:{wrong}:{a}:{duplicate}:{b}:{missing}', ['liba.so','libb.so'], None, f'{a}:{b}', False, False),
        ('relative', '$ORIGIN/lib:relative/../lib:'+a, ['liba.so'], '/excluded', '$ORIGIN/lib:relative/../lib', False, False),
        ('no-needed', a+':$ORIGIN:relative', [], None, '$ORIGIN:relative', False, False),
        ('prefix', f'{a}:{b}', ['liba.so','libb.so'], b, b, False, False),
        ('empty-prefix-list', a, ['liba.so'], '', a, False, False),
        ('interior-empty-prefix', a, ['liba.so'], '/excluded::/other', a, False, False),
        ('trailing-empty-prefix', a, ['liba.so'], '/excluded:', '', False, False),
        ('elf32-candidate', elf32, ['liba.so'], None, elf32, False, False),
        ('foreign-numeric', foreign_numeric+':'+a, ['liba.so'], None, a, False, False),
        ('foreign-wire', foreign_wire+':'+a, ['liba.so'], None, foreign_wire, False, False),
        ('resolved-before-malformed', a+':'+bad, ['liba.so'], None, a, False, False),
        ('duplicate-needed', a+':'+duplicate, ['liba.so','liba.so'], None, a, False, False),
        ('shared-soname', a+':'+duplicate, ['liba.so'], None, a, False, True),
        ('malformed', bad, ['liba.so'], None, None, True, False),
        ('not-directory', str(notdir), ['liba.so'], None, None, True, False),
    ]
    for name, old, needed, prefixes, expected, failure, alias in cases:
        source = root/(name+'.source')
        fixture(source, old, needed, alias)
        before = hashlib.sha256(source.read_bytes()).hexdigest()
        for tool, cpp in [(binary, False)] + ([(oracle, True)] if oracle else []):
            output = root/(name+('.cpp' if cpp else '.lean'))
            shutil.copyfile(source, output)
            args = [tool, '--shrink-rpath' if cpp else 'shrink-rpath']
            if prefixes is not None:
                args += ['--allowed-rpath-prefixes' if cpp else '--allowed-prefixes', prefixes]
            result = subprocess.run(args+[str(output)], capture_output=True, text=True)
            assert (result.returncode != 0) == failure, (name, tool, result.returncode, result.stderr)
            if failure:
                assert output.read_bytes() == source.read_bytes(), (name, 'failed operation wrote bytes')
            else:
                printed = subprocess.check_output([tool, '--print-rpath' if cpp else 'print-rpath', str(output)], text=True).rstrip('\n')
                assert printed == expected, (name, tool, printed, expected)
                if alias:
                    soname = subprocess.check_output([tool, '--print-soname' if cpp else 'print-soname', str(output)], text=True).rstrip('\n')
                    assert soname == old, (name, 'shared SONAME changed', soname, old)
            assert hashlib.sha256(source.read_bytes()).hexdigest() == before, (name, 'fixture mutated')
    print(f'PASS: {len(cases)} shrink selection/error/alias cases' + (' against upstream' if oracle else ' (upstream comparison unavailable)'))
PY
