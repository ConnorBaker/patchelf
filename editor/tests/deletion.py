"""Compare deletion of dynamic rows with the observations of a relocated GNU executable on glibc."""
import struct
import subprocess


def check(reference, compact, work, library, run, readelf, dynamic, sections):
    root = work / 'deletion'
    lib = root / 'lib'
    alt = lib / 'alternate'
    bin_dir = root / 'bin'
    alt.mkdir(parents=True)
    bin_dir.mkdir()
    version = root / 'version.map'
    version.write_text('CHECK_1 { global: package_value; local: *; };')
    first, unused, bridge = 'libfirst.so', 'libunused.so', 'libbridge.so'
    other = 'libother-versioned.so'
    for directory, name, value in [(lib, first, 17), (alt, first, 29), (alt, other, 41)]:
        library(directory / name, f'int package_value(void) {{ return {value}; }}',
                f'-Wl,-soname,{name},--version-script={version}')
    library(lib / unused, 'int unused(void){return 0;}', f'-Wl,-soname,{unused}')
    library(lib / bridge, 'int bridge(void){return 0;}', f'-Wl,-soname,{bridge}')
    library(alt / bridge, 'int bridge(void){return 0;}', f'-Wl,-soname,{bridge},--no-as-needed',
            f'-L{alt}', '-lfirst', '-Wl,-rpath,$ORIGIN/alternate')
    path = '$ORIGIN/../lib:/unused-deletion-directory'
    source = bin_dir / 'source'
    run(['cc', '-fuse-ld=bfd', '-fPIE', '-pie', '-x', 'c', '-', '-x', 'none', '-o', source,
         f'-Wl,--enable-new-dtags,-rpath,{path},--spare-dynamic-tags=8,--no-as-needed',
         f'-L{lib}', '-lfirst', '-lunused', '-lbridge'],
        data='extern int package_value(void); int main(void) { return package_value(); }')

    def execute(file, env=None):
        return subprocess.run([file], env={'LC_ALL': 'C', **(env or {})}, cwd=work,
                              text=True, capture_output=True)

    def table(data):
        section, = [s for s in sections(data)[2] if s[1] == 6]
        start, size = section[4:6]
        pairs = list(struct.iter_unpack('<QQ', data[start:start + size]))
        stop = next(i for i, (tag, _) in enumerate(pairs) if tag == 0)
        return start, size, pairs[:stop]

    # Retain the last, executable RUNPATH. Insert distinct earlier path rows among
    # repeated NEEDEDs, making order and occurrence observable independently.
    data = bytearray(source.read_bytes())
    start, size, rows = table(data)
    pool, _, _ = dynamic(data)
    unused_idx, = [v for t, v in rows if t == 1 and pool[v:].split(b'\0', 1)[0] == unused.encode()]
    plain = bin_dir / 'single-path'
    plain.write_bytes(data)
    positional = bin_dir / 'positional'
    flagged = list(rows)
    flagged.insert(rows.index((1, unused_idx)), (0x6ffffdfd, 1))  # DT_POSFLAG_1, DF_P1_LAZYLOAD
    flagged_data = data.copy()
    flagged_data[start:start+16*len(flagged)] = b''.join(struct.pack('<QQ', *row) for row in flagged)
    positional.write_bytes(flagged_data)
    rows = [(1, unused_idx), (15, unused_idx), (29, unused_idx)] + rows + [(1, unused_idx)]
    assert (len(rows) + 1) * 16 <= size
    data[start:start+16*len(rows)] = b''.join(struct.pack('<QQ', *row) for row in rows)
    source.write_bytes(data)
    needed = readelf(source)[0]
    assert needed.count(unused) == 3 and execute(source).returncode == 17
    assert execute(source, {'LD_PRELOAD': str(alt / other)}).returncode == 41
    arg = root / 'remove-name'
    arg.write_bytes(unused.encode())
    raw = path.encode() + b'\0'
    pos = data.index(raw)
    orphans, dropped, bare = [], [], []
    for label, editor in [('upstream', reference), ('compact', compact)]:
        def edit(name, *args, stdout='', src=source):
            out = bin_dir / f'{label}-{name}'
            result = run([editor, *args, '--output', out, src])
            assert (result.stdout, result.stderr) == (stdout, ''), result
            return out

        combined = edit('compound', '--replace-needed', unused, 'unused-renamed.so', '--set-rpath', 'ignored',
                        '--print-needed', '--remove-rpath', '--remove-needed', '@' + str(arg), '--print-rpath',
                        stdout='\n'.join([path, *needed, '']))
        after = combined.read_bytes()
        assert table(after)[2] == [(t, v) for t, v in rows if t not in (15, 29) and (t, v) != (1, unused_idx)]
        assert after[pos:pos+len(raw)] == raw and readelf(combined)[:2] == ([n for n in needed if n != unused], [])
        assert run([editor, '--print-rpath', combined]).stdout == '\n'
        again = edit('repeat', '--remove-rpath', '--remove-needed', unused, src=combined)
        assert again.read_bytes() == after
        assert raw not in edit('set', '--set-rpath', 'x', src=plain).read_bytes()
        def marked_by_flag(out):
            kept = table(out.read_bytes())[2]
            return [pool[v:].split(b'\0', 1)[0] for (t, _), (tag, v) in zip(kept, kept[1:])
                    if t == 0x6ffffdfd and tag == 1]
        protected = edit('positional', '--remove-needed', unused, src=positional)
        assert sum(t == 0x6ffffdfd for t, _ in table(protected.read_bytes())[2]) == (label == 'upstream')
        assert marked_by_flag(protected) == ([bridge.encode()] if label == 'upstream' else [])
        retained = edit('positional-retained', '--remove-needed', first, src=positional)
        assert marked_by_flag(retained) == [unused.encode()]
        bare.append(combined)
        dropped.append(edit('unused', '--remove-needed', '@' + str(arg)))
        orphan = edit('first', '--remove-needed', first)
        assert first not in readelf(orphan)[0] and f'File: {first}  ' in run(['readelf', '-WV', orphan]).stdout
        orphans.append(orphan)

    # A marker alone is a conservative cache signal. Only operations which
    # invalidate an upstream resolution cache must refuse this profile.
    marked = root / 'marked'
    marked.write_bytes(plain.read_bytes() + b'NixOS\0')
    dest = root / 'marked-out'
    run([compact, '--remove-needed', 'absent.so', '--output', dest, marked])
    assert dest.read_bytes() == marked.read_bytes()
    for args in [('--remove-needed', unused), ('--remove-rpath',)]:
        dest.write_bytes(b'sentinel')
        result = run([compact, *args, '--output', dest, marked], ok=False)
        assert result.returncode and 'cache' in result.stderr and dest.read_bytes() == b'sentinel'

    # The RELATIVE relocation makes a live pointer to the DT_RELAENT operand.
    # Stable row deletion would replace the word it observes with DT_RELACOUNT.
    observer = root / 'dynamic-observer'
    library(observer, 'static long x=17; static long *volatile p=&x; int observe(void){return *p;}',
            '-Wl,--enable-new-dtags,-rpath,/unused')
    image = bytearray(observer.read_bytes())
    _, _, entries = table(image)
    i = next(i for i,(tag,_) in enumerate(entries) if tag == 9)
    assert entries[i:i+2] == [(9,24),(0x6ffffff9,1)] and (29 in dict(entries[:i]))
    secs = sections(image)[2]
    dyn, = [s for s in secs if s[1] == 6]
    rela, = [s for s in secs if s[1] == 4 and s[3] == dict(entries)[7]]
    assert struct.unpack_from('<Q',image,rela[4]+8)[0] in (8,1027)
    struct.pack_into('<Q',image,rela[4]+16,dyn[3]+16*i+8)
    observer.write_bytes(image)
    assert run([work/'load',observer]).stdout == '24\n'
    upstream_observer = root / 'upstream-observer'
    run([reference,'--remove-rpath','--output',upstream_observer,observer])
    assert run([work/'load',upstream_observer]).stdout == '1\n'
    dest.write_bytes(b'sentinel')
    refused = run([compact,'--remove-rpath','--output',dest,observer],ok=False)
    assert refused.returncode and 'relocation' in refused.stderr and dest.read_bytes() == b'sentinel'

    marked = bin_dir / 'cache-marked'
    marked.write_bytes(source.read_bytes() + b'NixOS\0')
    dest = bin_dir / 'cache-output'
    run([compact, '--remove-needed', 'not-a-needed-name', '--output', dest, marked])
    assert dest.read_bytes() == marked.read_bytes()
    for args in [['--remove-needed', unused], ['--remove-rpath']]:
        dest.write_bytes(b'previous output')
        result = run([compact, *args, '--output', dest, marked], ok=False)
        assert result.returncode and 'cache' in result.stderr and dest.read_bytes() == b'previous output'

    moved = root.rename(work / 'deletion-moved')
    def relocated(file):
        return moved / file.relative_to(root)
    for out in bare:
        assert first in execute(relocated(out)).stderr
        assert execute(relocated(out), {'LD_LIBRARY_PATH': str(relocated(lib))}).returncode == 17
    for out in orphans:
        for env in [{}, {'LD_PRELOAD': str(relocated(alt / other))}]:
            failure = execute(relocated(out), env)
            assert failure.returncode == 127 and '_dl_check_map_versions' in failure.stderr, failure
    # Only the bridge changes. Its private RUNPATH now brings in the same
    # version owner transitively, backed by the alternate implementation.
    relocated(alt / bridge).replace(relocated(lib / bridge))
    for out in orphans:
        assert execute(relocated(out)).returncode == 29
    relocated(alt / first).unlink()
    for out in orphans:
        missing = execute(relocated(out))
        assert missing.returncode == 127 and first in missing.stderr and '_dl_check_map_versions' not in missing.stderr
    relocated(lib / unused).unlink()
    assert unused in execute(relocated(source)).stderr
    for out in dropped:
        assert execute(relocated(out)).returncode == 17
