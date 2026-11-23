"""Execute a versioned dependency substitution after moving the whole package."""
import re
import subprocess


def check(reference, compact, work, library, run, readelf, old, new):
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
