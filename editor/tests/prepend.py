"""Check NEEDED and absent RUNPATH insertion against the GNU file and runtime readers."""
import os
import struct
import subprocess


def check(reference, compact, work, library, run, readelf, dynamic, sections):
    pkg = work / 'prepend'
    app, lib = pkg / 'app', pkg / 'lib'
    app.mkdir(parents=True)
    lib.mkdir()
    base, plain, raw = b'libbase.so', b'Zextra.so', b'\xffextra.so'
    path = b'$ORIGIN/../lib'
    at = work / 'raw-needed'
    at.write_bytes(raw)
    version = work / 'prepend.map'
    version.write_text('ADD_1 { global: base_value; local: *; };')
    library(lib / 'libbase.so', 'int base_value(void) { return 77; }',
            '-Wl,-soname,libbase.so', f'-Wl,--version-script={version}')
    for name in (plain, raw):
        library(lib / os.fsdecode(name), 'int extra(void) { return 1; }')
    unknown = (0x6000f00d, 0x55667788)
    end = (0, 0x1234)

    def table(data):
        s, = (s for s in sections(data)[2] if s[1] == 6)
        rows = list(struct.iter_unpack('<QQ', data[s[4]:s[4]+s[5]]))
        stop = next(i for i, (tag, _) in enumerate(rows) if tag == 0)
        return s[4], rows[:stop], rows[stop], len(rows)-stop-1

    def fixture(spare):
        source = app / f'source-{spare}'
        library(source, 'extern int base_value(void); int observe(void) { return base_value(); }',
                '-L' + str(lib), '-lbase', '-Wl,-soname,libguest.so', f'-Wl,--spare-dynamic-tags={spare+1}')
        data = bytearray(source.read_bytes())
        start, rows, _, free = table(data)
        assert free == spare+1
        for i, row in enumerate(rows[:2] + [unknown] + rows[2:] + [end]):
            struct.pack_into('<QQ', data, start+16*i, *row)
        source.write_bytes(data)
        assert table(data)[3] == spare and readelf(source)[:3] == (['libbase.so'], [], ['libguest.so'])
        assert run([work / 'load', source], env={'LD_LIBRARY_PATH': str(lib)}).stdout == '77\n'
        return source

    def cmd(args):
        return subprocess.run(args, capture_output=True, env={'LC_ALL': 'C'})

    def views(file, tags, names, paths, residual=end):
        data = file.read_bytes()
        _, rows, stop, _ = table(data)
        assert [tag for tag, _ in rows] == tags and unknown in rows and stop == residual, (file, rows, tags)
        pool, words, _ = dynamic(data)
        def names_at(tag):
            indices = [struct.unpack_from('<Q', data, pos)[0] for pos in words.get(tag, [])]
            return [pool[i:pool.index(0, i)] for i in indices]
        assert [names_at(t) for t in (1, 29, 14)] == [names, paths, [b'libguest.so']]
        versions = run(['readelf', '-WV', file]).stdout
        assert 'File: libbase.so' in versions and 'Name: ADD_1' in versions

    cases = [(fixture(n), n) for n in (0, 1, 6)]
    # The old section ranges include the dormant records after the first NULL.
    source = cases[-1][0]
    before = source.read_bytes()
    entries = sections(before)[2]
    owner, = (s for s in entries if s[1] == 6)
    kept = app / 'fixed-first-path.so'
    result = cmd([compact, '--no-clobber-old-sections', '--print-rpath', '--set-rpath', path, '--output', kept, source])
    assert (result.returncode, result.stdout, result.stderr) == (0, b'\n', b''), result
    after = kept.read_bytes()
    for section in (owner, entries[owner[6]]):
        start, size = section[4:6]
        assert before[start:start+size] == after[start:start+size]
    assert cmd([compact, '--print-rpath', kept]).stdout == path + b'\n'
    assert run([work / 'load', kept]).stdout == '77\n'
    added = app / 'fixed-first-add.so'
    result = cmd([compact, '--no-clobber-old-sections', '--add-rpath', path, '--output', added, source])
    assert (result.returncode, result.stdout, result.stderr) == (0, b'', b'') and added.read_bytes() == after, result
    twice = app / 'fixed-existing-add.so'
    result = cmd([compact, '--no-clobber-old-sections', '--print-rpath', '--add-rpath', path, '--output', twice, added])
    assert (result.returncode, result.stdout, result.stderr) == (0, path + b'\n', b''), result
    assert cmd([compact, '--print-rpath', twice]).stdout == path + b':' + path + b'\n' and run([work / 'load', twice]).stdout == '77\n'
    queries = ['--print-needed', '--print-rpath']
    moved = []
    for label, binary in [('upstream', reference), ('compact', compact)]:
        for source, spare in cases:
            original = source.read_bytes()
            baseline = [tag for tag, _ in table(original)[1]]
            if spare < 2:
                for flag, operand, tag in [('--add-needed', base, 1), ('--set-rpath', path, 29),
                                           ('--add-rpath', path, 29)]:
                    out = app / f'{label}-{spare}-{flag}'
                    out.write_bytes(b'keep')
                    result = cmd([binary, *queries, flag, operand, '--output', out, source])
                    assert source.read_bytes() == original
                    assert (result.returncode, result.stdout, result.stderr) == (0, b'\nlibbase.so\n', b''), result
                    views(out, [tag]+baseline, [base, base] if tag == 1 else [base], [] if tag == 1 else [path])
                continue
            out = app / f'{label}-joined'
            result = cmd([binary, *queries, '--add-needed', '@'+str(at), '--add-needed', base,
                          '--add-needed', plain, '--add-needed', '@'+str(at), '--set-rpath', path,
                          '--output', out, source])
            assert (result.returncode, result.stdout, result.stderr) == (0, b'\nlibbase.so\n', b''), result
            assert source.read_bytes() == original
            needed = [plain, base, raw, base]
            views(out, [1, 1, 1, 29]+baseline, needed, [path])
            after = cmd([binary, *queries, out])
            assert (after.returncode, after.stdout, after.stderr) == (0, b'\n'.join([path, *needed, b'']), b'')
            moved.append(out.relative_to(pkg))

        # ADD reads these windows after the first SET. Its original NULL operand is nonzero.
        for source, spare in (cases[0],cases[-1]):
            kept = app/f'{label}-kept-{spare}'
            out = app/f'{label}-kept-add-{spare}'
            flag = '--no-clobber-old-sections'
            assert cmd([binary,flag,'--set-rpath',path,'--output',kept,source]).returncode == 0
            phase = kept.read_bytes()
            entries = sections(phase)[2]
            dyn, = (s for s in entries if s[1] == 6)
            args = [flag,'--set-rpath',path,'--add-needed',base,'--add-needed','@'+str(at),'--output',out,source]
            assert cmd([binary,*args]).returncode == 0
            data = out.read_bytes()
            printed = cmd([binary,*queries,*args])
            assert (printed.returncode,printed.stdout,printed.stderr,out.read_bytes()) == (0,b'\nlibbase.so\n',b'',data)
            for sec in (dyn,entries[dyn[6]]):
                begin, length = sec[4:6]
                assert data[begin:begin+length] == phase[begin:begin+length]
            assert cmd([binary,'--print-needed',out]).stdout == b'\n'.join([base,raw,base,b''])
            moved.append(out.relative_to(pkg))

        # Removal frees a row for reinsertion only if the vacated storage is writable.
        original = bytearray(cases[0][0].read_bytes())
        start, rows, _, _ = table(original)
        for value in (0, end[1]):
            source = app / f'swap-source-{value}'
            struct.pack_into('<Q', original, start+16*len(rows)+8, value)
            source.write_bytes(original)
            out = app / f'{label}-swap-{value}'
            out.write_bytes(b'keep')
            result = cmd([binary, '--remove-needed', base, '--add-needed', base, '--output', out, source])
            assert source.read_bytes() == original
            assert (result.returncode, result.stdout, result.stderr) == (0, b'', b''), result
            # Upstream clears the terminator on removal. The compact table carries
            # its operand through both edits, including across a nonzero spare.
            residual = (0, value if label == 'compact' else 0)
            views(out, [tag for tag, _ in rows], [base], [], residual=residual)
            assert run([work/'load', out], env={'LD_LIBRARY_PATH':str(lib)}).stdout == '77\n'

    dest = work / 'moved-prepend'
    pkg.rename(dest)
    for file in moved:
        assert run([work / 'load', dest / file]).stdout == '77\n'
    (dest / 'lib' / os.fsdecode(raw)).unlink()
    for file in moved:
        missing = cmd([work / 'load', dest / file])
        assert missing.returncode == 1 and raw in missing.stderr, missing
