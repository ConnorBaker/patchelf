"""Read versioned definitions and relocated pointers through the native loader after a public rename."""
from pathlib import Path
import os
import struct
import subprocess


def fixture(output, style, library):
    versions = output.parent / 'versions'
    versions.write_text('V1 { global: vapi; }; V2 { global: vapi; stored; padding_export_*; local: *; } V1;')
    body = '''int older(void){return 11;} int latest(void){return 22;}
__asm__(".symver older,vapi@V1"); __asm__(".symver latest,vapi@@V2");
extern int vapi(void); int (*stored)(void) = vapi;
''' + ''.join(f'int padding_export_{i}(void){{return {i};}}\n' for i in range(10, 40))
    library(output, body, f'-Wl,--hash-style={style},--version-script={versions}')


def symbol_names(file, sections):
    b = file.read_bytes()
    _, _, rows = sections(b)
    table = next(row for row in rows if row[1] == 11)
    pool = rows[table[6]][4]
    names = []
    for row in range(table[4], table[4]+table[5], table[9]):
        offset = pool + struct.unpack_from('<I', b, row)[0]
        names.append(b[offset:b.index(0, offset)].decode())
    return names


def check(reference, compact, work, library, sections, run):
    d = work / 'versioned-symbols'
    d.mkdir()
    mapping = d / os.fsdecode(b'map-\xff')
    for contents, error in ((b'a\xfe b\na\xfe c\n', b":2: Name 'a\xfe' appears twice in the map file"),
                            (b'a b@\xfe\n', b':1: Name pair contains version tag: a b@\xfe')):
        mapping.write_bytes(contents)
        for tool in (reference, compact):
            result = run([tool, '--rename-dynamic-symbols', mapping, '--help'], ok=False, text=False)
            assert (result.returncode, result.stdout, result.stderr) == (1, b'', b'patchelf: ' + os.fsencode(mapping) + error + b'\n')
    probe = d / 'lookup'
    run(['cc', '-Wall', '-Werror', Path(__file__).with_name('rename_lookup.c'), '-ldl', '-o', probe])
    swapped_gnu_buckets(reference, compact, d, probe, library, sections, run)
    streamed_map(reference, compact, d, library, probe, run)
    for style in ('gnu', 'sysv', 'both'):
        original = d / (style+'.so')
        fixture(original, style, library)
        source_names = symbol_names(original, sections)
        index = str(source_names.index('vapi'))
        def call(file, requested, missing):
            return run([probe, file, requested, index, missing]).stdout.split()
        baseline = call(original, 'vapi', 'fresh_package_name')
        assert baseline == ['22', '11', '22', '22', 'vapi']
        for target in ('fresh_package_name', 'padding_export_10'):
            mapping = d / 'map'
            # GNU emits the version label itself as an ABS symbol. The name of
            # that symbol may change while its version-definition spelling stays V2.
            replacements = {'vapi': target, 'V2': 'renamed_version_label'}
            assert 'V2' in source_names
            mapping.write_text(''.join(f'{old} {new}\n' for old, new in replacements.items()))
            output = d / 'edited.so'
            for tool in (reference, compact):
                output.write_bytes(b'prior output')
                edit = run([tool, '--rename-dynamic-symbols', mapping, '--output', output, original], ok=False)
                if edit.returncode:
                    assert tool == compact and target == 'padding_export_10' and output.read_bytes() == b'prior output', (style, edit.stderr)
                    continue
                names = symbol_names(output, sections)
                assert sorted(names) == sorted(replacements.get(n, n) for n in source_names)
                result = call(output, target, 'vapi')
                if target == 'fresh_package_name':
                    assert result[:4] == baseline[:4]
                if tool == reference:
                    expected = result
                else:
                    assert result[:4] == expected[:4] and result[4] == target, (style, target, result, expected)
            if target == 'fresh_package_name':
                source = original.read_bytes()
                _, _, rows = sections(source)
                dynamic, = (s for s in rows if s[1] == 6)
                for tool in (reference, compact):
                    query = ['--print-rpath', '--print-needed']
                    expected = run([tool, *query, original]).stdout
                    result = run([tool, '--no-clobber-old-sections', '--add-debug-tag', *query,
                                  '--rename-dynamic-symbols', mapping, '--output', output, original])
                    assert result.stdout == expected and call(output, target, 'vapi')[:4] == baseline[:4]
                    emitted = output.read_bytes()
                    for owner in (dynamic, rows[dynamic[6]]):
                        off, size = owner[4:6]
                        assert emitted[off:off+size] == source[off:off+size], (tool, style, off)
        cleared_versions(reference, compact, original, probe, style, index, run)
    empty_buckets(compact, d, probe, library, sections, run)
    watched_hash_bytes(compact, d, library, sections, run)


def swapped_gnu_buckets(reference, compact, work, probe, library, sections, run):
    source, mapping = work / 'two-exports.so', work / 'swap-exports'
    library(source, 'int foo(void){return 11;} int bar(void){return 22;}', '-Wl,--hash-style=gnu,-s,--eh-frame-hdr')
    mapping.write_text('foo bar\nbar foo\n')

    def heads(path):
        data = path.read_bytes()
        table, = (s for s in sections(data)[2] if s[1] == 0x6ffffff6)
        count, _, bloom, _ = struct.unpack_from('<4I', data, table[4])
        slots = struct.unpack_from(f'<{count}I', data, table[4] + 16 + 8*bloom)
        return [i for i in slots if i]

    def calls(path):
        return [int(run([probe, path, name]).stdout) for name in ('foo', 'bar')]

    def programs(data):
        start, = struct.unpack_from('<Q', data, 32)
        stride, count = struct.unpack_from('<HH', data, 54)
        return [(pos, struct.unpack_from('<II6Q', data, pos)) for pos in range(start, start+stride*count, stride)]

    def note_bytes(data):
        entries = [p for _, p in programs(data)]
        note, = (p for p in entries if p[0] == 4)
        assert note[5:7] == (1, 1)
        page = os.sysconf('SC_PAGE_SIZE')
        va = note[3]
        load = next(p for p in reversed(entries) if p[0] == 1 and p[6] and
                    p[3]//page <= va//page <= (p[3]+p[6]-1)//page)
        return data[note[2]], data[(load[2]//page)*page + va - (load[3]//page)*page]

    assert len(heads(source)) == 2 and calls(source) == [11, 22]
    for tool in (reference, compact):
        forward, printed, reverse = (work / (name + '.so') for name in ('swapped', 'printed-swap', 'reversed-swap'))
        for target, flags in ((forward, []), (printed, ['--print-rpath'])):
            result = run([tool, *flags, '--rename-dynamic-symbols', mapping, '--output', target, source])
            assert result.stdout == ('\n' if flags else '')
        assert printed.read_bytes() == forward.read_bytes()
        run([tool, '--rename-dynamic-symbols', mapping, '--output', reverse, forward])
        for path, expected in ((forward, [22, 11]), (reverse, [11, 22])):
            active = heads(path)
            assert calls(path) == expected and active and active == sorted(active), (path, active)

    # The NOTE file payload is a copy. Its virtual reader sees the original bucket count.
    raw = source.read_bytes()
    gnu, = (s for s in sections(raw)[2] if s[1] == 0x6ffffff6)
    slot = next(pos for pos, p in programs(raw) if p[0] == 0x6474e550)
    for delta in (0, 1):
        held, output = work / f'count-note-{delta}.so', work / 'count-note-result.so'
        at, va = gnu[4] + delta, gnu[3] + delta
        data = bytearray(raw)
        data.append(raw[at])
        struct.pack_into('<II6Q', data, slot, 4, 4, len(raw), va, va, 1, 1, 1)
        held.write_bytes(data)
        old_note = note_bytes(data)
        assert old_note == (raw[at], raw[at]) and calls(held) == [11, 22]
        output.write_bytes(b'prior output')
        result = run([compact, '--rename-dynamic-symbols', mapping, '--output', output, held], ok=False)
        if result.returncode:
            assert delta == 0 and output.read_bytes() == b'prior output'
            continue
        assert note_bytes(output.read_bytes()) == old_note
        assert heads(output) == sorted(heads(output)) and calls(output) == [22, 11]


def streamed_map(reference, compact, work, library, probe, run):
    original = work / 'stream.so'
    output = work / 'stream-edited.so'
    library(original, 'int old_api(void){return 73;}', '-Wl,--hash-style=both')
    row = b'old_api new_api\n'
    for tool in (reference, compact):
        for body, error in ((row + b' \t\n', b''), (row + b'missing\n',
                b'patchelf: /dev/stdin:2: Map file line is missing the second element\n')):
            output.write_bytes(b'prior')
            args = [tool, '--rename-dynamic-symbols', '/dev/stdin', '--output', output, original]
            with subprocess.Popen(args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
                proc.stdin.write(body)
                proc.stdin.flush()
                try:
                    status = proc.wait(timeout=5)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                assert (status, proc.stdout.read(), proc.stderr.read()) == (int(bool(error)), b'', error)
            if error:
                assert output.read_bytes() == b'prior'
            else:
                assert run([probe, output, 'old_api']).stdout == 'absent\n'
                assert run([probe, output, 'new_api']).stdout == '73\n'


def cleared_versions(reference, compact, original, probe, style, index, run):
    # Distinct versioned definitions become two candidates for an unversioned lookup.
    # Glibc uses the GNU index when both indexes are present.
    cleared = original.with_suffix('.cleared')
    run([reference, '--clear-symbol-version', 'vapi', '--output', cleared, original])
    def answers(file, name, missing):
        return run([probe,file,name,index,missing,'unversioned']).stdout.split()[:4]
    old = answers(cleared,'vapi','fresh_api')
    assert old[0] in ('11','22') and old[1:] == ['-1','-1',old[0]]
    mapping = original.parent/'clear-map'
    for src, dst in (('vapi','fresh_api'),('padding_export_10','fresh_padding')):
        mapping.write_text(f'{src} {dst}\n')
        for tool in (reference, compact):
            out = original.with_suffix('.cleared.edit')
            out.write_bytes(b'prior')
            edit = run([tool,'--rename-dynamic-symbols',mapping,'--output',out,cleared],ok=False)
            if edit.returncode:
                assert tool == compact and src == 'vapi' and out.read_bytes() == b'prior', edit.stderr
                continue
            if src == 'vapi':
                actual = answers(out,dst,src)
                if tool == reference:
                    expected = actual
                else:
                    assert actual == expected, (style, actual, expected)
            else:
                assert answers(out,'vapi',src) == old
                assert run([probe,out,dst]).stdout == '10\n'


def empty_buckets(compact, d, probe, library, sections, run):
    original = d / 'reachable.so'
    library(original, 'int retained_symbol(void){return 37;} int old_name(void){return 41;}',
            '-Wl,--hash-style=gnu')
    raw = bytearray(original.read_bytes())
    _, _, rows = sections(raw)
    table = next(row for row in rows if row[1] == 0x6ffffff6)
    count, _, bloom, _ = struct.unpack_from('<4I', raw, table[4])
    at = table[4] + 16 + 8*bloom
    assert any(raw[at:at+4*count])
    raw[at:at+4*count] = bytes(4*count)
    hidden = d / 'unreachable.so'
    hidden.write_bytes(raw)
    original_names = symbol_names(original, sections)
    assert symbol_names(hidden, sections) == original_names
    mapping = d / 'rename-one'
    mapping.write_text('old_name changed_name\n')
    def value(file, name): return run([probe, file, name]).stdout.strip()
    for file, kept, renamed in ((original, '37', '41'), (hidden, 'absent', 'absent')):
        assert [value(file, name) for name in ('retained_symbol','old_name')] == [kept,renamed]
        output = d / 'rename-one.so'
        run([compact,'--rename-dynamic-symbols',mapping,'--output',output,file])
        assert symbol_names(output, sections) == ['changed_name' if s == 'old_name' else s for s in original_names]
        assert [value(output, n) for n in ('retained_symbol','changed_name','old_name')] == [kept,renamed,'absent']


def watched_hash_bytes(compact, d, library, sections, run):
    from ctypes import CDLL, c_ubyte

    original = d / 'hash-reader.so'
    library(original, 'int a(void){return 41;} int b(void){return 73;} unsigned char watched=77;',
            '-Wl,--hash-style=both')
    mapping = d / 'swap'
    mapping.write_text('a b\nb a\n')
    plain = d / 'swapped.so'
    def swap(src, dst):
        return run([compact, '--rename-dynamic-symbols', mapping, '--output', dst, src], ok=False)
    assert swap(original, plain).returncode == 0
    before, after = original.read_bytes(), plain.read_bytes()
    _, _, rows = sections(before)
    sym = next(r for r in rows if r[1] == 11)
    index = symbol_names(original, sections).index('watched')
    record = sym[4] + index*sym[9]
    for i, table in enumerate(rows):
        if table[1] not in (5, 0x6ffffff6):
            continue
        for changed in (True, False):
            offset = next(j for j in range(table[4], table[4]+table[5]) if (before[j] != after[j]) == changed)
            data = bytearray(before)
            struct.pack_into('<HQ', data, record+6, i, table[3]+offset-table[4])
            src, dst = (d / f'watch-{i}-{changed}-{k}.so' for k in ('src','out'))
            src.write_bytes(data)
            def value(path): return c_ubyte.in_dll(CDLL(str(path)), 'watched').value
            assert value(src) == before[offset]
            dst.write_bytes(b'prior output')
            result = swap(src, dst)
            if changed:
                assert result.returncode and 'observed storage' in result.stderr and dst.read_bytes() == b'prior output'
            else:
                assert result.returncode == 0 and value(dst) == value(src)
