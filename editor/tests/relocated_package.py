"""Execute a versioned dependency substitution after moving the whole package."""
import re
import struct
import subprocess


def check(reference, compact, work, library, run, readelf, old, new, *, dynamic=None):
    donor = work / 'relocation-donor'
    donor.mkdir()
    unrelated = work / 'unrelated-cwd'
    unrelated.mkdir()
    script = donor / 'exports.map'
    script.write_text('CHECK_1 { global: package_value; local: *; };')
    for name, value in [(old, 17), (new, 29)]:
        library(donor / name, f'int package_value(void) {{ return {value}; }}',
                f'-Wl,-soname,{name},--version-script={script}')

    def execute(file):
        return subprocess.run([file], cwd=unrelated, env={'LC_ALL': 'C'}, capture_output=True, text=True)

    def version_owner(file, name):
        versions = run(['readelf', '-WV', file]).stdout
        return re.search(r'File: ' + re.escape(name) + r'\s+Cnt: 1\n[^\n]*Name: CHECK_1\b', versions)

    if dynamic is not None:
        ordered_indices(compact, donor, work / 'load', library, run, readelf, version_owner, dynamic, old, new)
    path = '$ORIGIN/../lib'
    sources, packages = [], []
    for style, flags in [('default', []), ('exported', ['-Wl,--export-dynamic-symbol=main'])]:
        source = work / ('original-' + style)
        run(['cc', '-fuse-ld=bfd', '-fPIE', '-pie', '-Wl,--hash-style=gnu', *flags, '-x', 'c', '-', '-x', 'none', '-o', source,
             f'-L{donor}', '-lfirst', f'-Wl,--enable-new-dtags,-rpath,{donor}'],
            data='extern int package_value(void); int main(void) { return package_value(); }')
        original = execute(source)
        assert (original.returncode, original.stderr) == (17, ''), original
        needed, paths, _, _ = readelf(source)
        assert needed.count(old) == 1 and new not in needed and paths == [str(donor)] and version_owner(source, old)
        expected = [new if name == old else name for name in needed]
        sources.append(source)
        for label, binary in [('upstream', reference), ('compact', compact)]:
            stage = work / f'package-{style}-{label}'
            (stage / 'bin').mkdir(parents=True)
            (stage / 'lib').mkdir()
            (stage / 'lib' / new).write_bytes((donor / new).read_bytes())
            out = stage / 'bin' / 'program'
            run([binary, '--replace-needed', old, new, '--set-rpath', path, '--output', out, source])
            assert run([binary, '--print-needed', out]).stdout.splitlines() == expected
            assert run([binary, '--print-rpath', out]).stdout == path + '\n'
            assert readelf(out)[:2] == (expected, [path]) and version_owner(out, new)
            packages.append(stage)

    (donor / old).unlink()
    (donor / new).unlink()
    for source in sources:
        missing = execute(source)
        assert missing.returncode != 0 and old in missing.stderr, missing
    for stage in packages:
        moved = stage.rename(work / ('moved-' + stage.name))
        program = moved / 'bin' / 'program'
        loaded = execute(program)
        assert (loaded.returncode, loaded.stdout, loaded.stderr) == (29, '', ''), loaded
        (moved / 'lib' / new).unlink()
        missing = execute(program)
        assert missing.returncode != 0 and new in missing.stderr, missing


def ordered_indices(compact, donor, loader, library, run, readelf, version_owner, dynamic, old, new):
    """DT_NEEDED and vn_file share a name but have independent numeric readers."""
    script = donor / 'readers.ld'
    script.write_text('SECTIONS { .dynamic : { *(.needbyte) *(.dynamic) } } INSERT BEFORE .got;\n'
                      'SECTIONS { .gnu.version_r : { *(.versionbyte) *(.gnu.version_r) } } INSERT AFTER .gnu.version;\n')
    marker = donor / 'readers.o'
    asm = ''
    for section, flags, symbol, offset in [('needbyte', 'aw', 'needed_hi', 9),
                                           ('versionbyte', 'a', 'version_lo', 4)]:
        asm += (f'.section .{section},"{flags}",%progbits\n.global {symbol}\n.type {symbol},%object\n'
                f'.set {symbol}, .+{offset}\n.size {symbol},1\n')
    run(['cc', '-x', 'assembler', '-c', '-', '-o', marker], data=asm+'.section .note.GNU-stack,"",%progbits\n')
    source = donor / 'ordered.so'

    # Only the second symbol's prefix changes length. Tune the first suffix to
    # have the same low byte as the old index, and the later suffix the same high byte.
    padding = 200
    for _ in range(2):
        body = ('extern int package_value(void); extern const unsigned char needed_hi,version_lo;\n'
                'int observe(void) {return version_lo*65536 + needed_hi*256 + package_value();}\n')
        for i, prefix in enumerate(['a'*145, 'z'*padding]):
            body += fr'int symbol{i} __asm__("\"{prefix}{new}\"") = {i};' + '\n'
        library(source, body, marker, f'-L{donor}', '-lfirst', '-Wl,-rpath,$ORIGIN', f'-Wl,-T,{script}')
        data = source.read_bytes()
        pool, words, _ = dynamic(data)
        needed, = struct.unpack_from('<Q', data, words[1][0])
        early, late = [i for i in range(len(pool)) if pool.startswith(new.encode()+b'\0', i)]
        padding += (early-needed) % 256
    assert version_owner(source, old) and pool.count(old.encode()+b'\0') == 1
    assert (early & 255) == (needed & 255) != (late & 255)
    assert early >> 8 != needed >> 8 == late >> 8

    retained = (needed & 0xff00) + ((needed & 255) << 16)
    assert int(run([loader, source]).stdout) == retained + 17
    for printing in (False, True):
        edited = donor / ('printed.so' if printing else 'quiet.so')
        edited.write_bytes(data)
        args = ['--print-needed'] if printing else []
        assert run([compact, *args, '--replace-needed', old, new, edited]).stdout == (old+'\n' if printing else '')
        assert readelf(edited)[0] == [new] and version_owner(edited, new)
        assert int(run([loader, edited]).stdout) == retained + 29
    assert (donor/'printed.so').read_bytes() == (donor/'quiet.so').read_bytes()
