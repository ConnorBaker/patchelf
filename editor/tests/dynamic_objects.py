"""Check declared object values when editing DYNAMIC on actual GNU DSOs."""
import struct
import sys


def check(compact, work, library, run, sections):
    space = work / 'dynamic-objects'
    space.mkdir()
    base, path = space / 'absent', space / 'present'
    for src, flags in [(base, []), (path, ['-Wl,-rpath,/old'])]:
        library(src, 'unsigned long watch=71; int observe(void){return 42;}',
                '-Wl,-soname,libwatch.so', *flags)

    def sample(file, width):
        return bytes.fromhex(run([sys.executable, '-c',
            'import ctypes as c,sys; s=c.CDLL(sys.argv[1]); print(bytes((c.c_ubyte*int(sys.argv[2])).in_dll(s,"watch")).hex())',
            file, str(width)]).stdout.strip())

    def marked(src, tag, lane, width, tables):
        data = bytearray(src.read_bytes())
        _, _, ss = sections(data)
        owner, dyn = next((i, s) for i, s in enumerate(ss) if s[1] == 6)
        row = next(i for i, (t, _) in enumerate(struct.iter_unpack('<QQ', data[dyn[4]:dyn[4]+dyn[5]])) if t == tag)
        count = 0
        for s in ss:
            if s[1] not in tables:
                continue
            pool = ss[s[6]]
            for off in range(s[4], s[4]+s[5], s[9]):
                idx = struct.unpack_from('<I', data, off)[0]
                if data[pool[4]+idx:pool[4]+idx+6] == b'watch\0':
                    struct.pack_into('<HQQ', data, off+6, owner, dyn[3]+16*row+lane, width)
                    count += 1
        assert count == len(tables)
        input_file = space / 'input'
        input_file.write_bytes(data)
        return input_file

    dest = space / 'out'
    # An unreferenced ordinary object, and a physically overlapping byte with the
    # same value in both layouts, do not prevent a useful edit.
    flags = ['--set-rpath', '$ORIGIN']
    for source, width in [(base, 8), (marked(base, 14, 1, 1, [2, 11]), 1)]:
        old = sample(source, width)
        run([compact, *flags, '--output', dest, source])
        assert sample(dest, width) == old

    # This object reads the DT_SYMENT value 24 in the running DSO. A missing RUNPATH can use
    # the original terminal row while preserving its eight bytes at the original VA.
    source = marked(base, 11, 8, 8, [2, 11])
    def loaded_syment(file):
        return run([sys.executable, '-c', '''
import ctypes as c, sys
s = c.CDLL(sys.argv[1])
dl = c.CDLL(None)
link = c.POINTER(c.c_size_t)()
dl.dlinfo.argtypes = [c.c_void_p, c.c_int, c.c_void_p]
assert dl.dlinfo(s._handle, 2, c.byref(link)) == 0
obj = c.c_uint64.in_dll(s, 'watch')
print(c.addressof(obj) - link[0], obj.value, s.observe())
''', file]).stdout
    before = loaded_syment(source)
    assert before.split()[1:] == ['24', '42']
    run([compact, *flags, '--output', dest, source])
    assert run([compact, '--print-rpath', dest]).stdout == '$ORIGIN\n'
    assert loaded_syment(dest) == before

    prefix_conflict = 'DYNAMIC prefix changes a retained reader'
    assignment_conflict = 'name assignment changes observed storage'
    for src, tag, lane, width, tables, args, error in [
        (base, 11, 8, 16, [2], flags, prefix_conflict),
        (base, 11, 8, 8, [11], ['--add-needed', 'libwatch.so'], prefix_conflict),
        (path, 29, 0, 8, [2, 11], ['--remove-rpath'], 'changed initialized DYNAMIC object'),
        (path, 29, 0, 8, [2, 11], ['--force-rpath', '--set-rpath', '/old'], assignment_conflict),
        (path, 29, 8, 8, [2, 11], ['--set-rpath', '/a/much/longer/fresh/path'], assignment_conflict),
    ]:
        source = marked(src, tag, lane, width, tables)
        dest.write_bytes(b'sentinel')
        edited = run([compact, *args, '--output', dest, source], ok=False)
        assert edited.returncode == 1 and edited.stderr.strip() == 'patchelf: '+error, edited
        assert dest.read_bytes() == b'sentinel'

    # gold gives the canonical table root an OBJECT symbol covering every row.
    # An otherwise identical local object with a different name observes raw bytes.
    root = bytearray(path.read_bytes())
    _, _, ss = sections(root)
    owner, dyn = next((i, s) for i, s in enumerate(ss) if s[1] == 6)
    symbols, = (s for s in ss if s[1] == 2)
    strings = ss[symbols[6]][4]
    for off in range(symbols[4], symbols[4]+symbols[5], symbols[9]):
        name = strings + struct.unpack_from('<I', root, off)[0]
        if root[name:name+9] == b'_DYNAMIC\0':
            struct.pack_into('<BBHQQ', root, off+4, 1, 2, owner, dyn[3], dyn[5])
            break
    else:
        raise AssertionError('missing local _DYNAMIC symbol')
    for canonical in (True, False):
        if not canonical:
            root[name] = ord('Q')
        source = space / 'table-root'
        source.write_bytes(root)
        dest.write_bytes(b'sentinel')
        changed = run([compact, '--remove-rpath', '--output', dest, source], ok=False)
        assert (changed.returncode == 0) == canonical, changed
        if canonical:
            assert sample(source, 8) == sample(dest, 8)
        else:
            assert dest.read_bytes() == b'sentinel' and 'changed initialized DYNAMIC object' in changed.stderr
