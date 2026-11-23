"""Compare the section pathname, kernel PT_INTERP and the loader inode mapped at AT_BASE."""
import errno
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

from program_headers import headers


GUEST = r'''
#include <stdio.h>
#include <sys/auxv.h>
static const char alternate[] __attribute__((used)) = ALTERNATE;
int main(void) {
    unsigned long base = getauxval(AT_BASE), lo, hi, ino;
    char line[4096];
    FILE *maps = fopen("/proc/self/maps", "r");
    if (!maps) return 1;
    while (fgets(line, sizeof line, maps))
        if (sscanf(line, "%lx-%lx %*s %*s %*s %lu", &lo, &hi, &ino) == 3 && lo <= base && base < hi) {
            printf("%lu\n", ino);
            return 0;
        }
    return 2;
}
'''


def check(reference, compact, work, run, sections, scanner=None):
    where = work / 'interpreter'
    where.mkdir()
    original, equal, short, long = [where / name for name in ('loader-original', 'loader-equal-aa', 'ld', 'long-'+'i'*80)]
    def views(file):
        data = file.read_bytes()
        phoff, rows = headers(file)
        i, = [i for i, r in enumerate(rows) if r[0] == 3]
        ph = rows[i]
        ss = sections(data)[2]
        names = ss[struct.unpack_from('<H',data,62)[0]]
        strings = data[names[4]:names[4]+names[5]]
        sec, = [s for s in ss if strings[s[0]:].split(b'\0',1)[0] == b'.interp']
        return data[sec[4]:sec[4]+sec[5]], data[ph[2]:ph[2]+ph[5]], phoff+56*i

    host = views(work / 'load')[1]
    assert host[-1:] == b'\0' and host[0:1] == b'/'
    for path in (original, equal, short, long):
        shutil.copy(os.fsdecode(host[:-1]), path)
    source = where / 'app'
    run(['cc', '-fuse-ld=bfd', '-x', 'c', '-', '-o', source, f'-Wl,--dynamic-linker={original}'],
        data=GUEST.replace('ALTERNATE', json.dumps(str(equal))))
    def process(file, path):
        guest = subprocess.run([file], cwd=where, env={'LC_ALL':'C'}, capture_output=True, text=True)
        assert (guest.returncode, guest.stdout, guest.stderr) == (0, f'{path.stat().st_ino}\n', ''), guest
    def missing(file, error):
        try:
            subprocess.run([file], check=True, cwd=where, env={'LC_ALL':'C'})
        except OSError as exc:
            assert exc.errno == error, exc
        else:
            raise AssertionError(f'{file} unexpectedly started')

    initial = source.read_bytes()
    old = os.fsencode(original) + b'\0'
    assert views(source)[:2] == (old, old)
    process(source, original)
    # Entry omits p_paddr. Two otherwise identical inputs must retain distinct
    # physical addresses when the interpreter shrinks at the original site.
    physical, physical_out = where/'physical', where/'physical-out'
    for address in (0x1234, 0x789a):
        data = bytearray(initial)
        struct.pack_into('<Q', data, views(source)[2]+24, address)
        physical.write_bytes(data)
        run([compact, '--set-interpreter', str(short), '--output', physical_out, physical])
        counted, kernel, row = views(physical_out)
        assert counted == kernel == os.fsencode(short)+b'\0'
        assert struct.unpack_from('<Q', physical_out.read_bytes(), row+24)[0] == address
        process(physical_out, short)
    split = where / 'split'
    data = bytearray(initial)
    alt = os.fsencode(equal) + b'\0'
    assert data.count(alt) == 1
    offset = data.index(alt)
    load, = [p for p in headers(source)[1] if p[0] == 1 and p[2] <= offset and offset+len(alt) <= p[2]+p[5]]
    va = load[3] + offset - load[2]
    struct.pack_into('<QQQQQ', data, views(source)[2]+8, offset, va, va, len(alt), len(alt))
    split.write_bytes(data)
    split.chmod(0o755)
    assert views(split)[:2] == (old, alt)
    process(split, equal)
    invalid = where / 'unterminated'
    bad = bytearray(initial)
    ph = views(source)[2]
    start, = struct.unpack_from('<Q', bad, ph+8)
    prefix = os.fsencode(short)+b'\0'
    bad[start:start+len(prefix)] = prefix
    # Linux fs/binfmt_elf.c checks the final byte before passing the first-NUL pathname to open_exec.
    padded = where / 'padded'
    padded.write_bytes(bad)
    padded.chmod(0o755)
    process(padded, short)
    bad[start+len(old)-1] = 33
    invalid.write_bytes(bad)
    invalid.chmod(0o755)
    missing(invalid, errno.ENOEXEC)

    for label, editor in [('upstream', reference), ('compact', compact)]:
        out = where / (label+'-out')
        def edit(src, *args, ok=True):
            return run([editor, *args, '--output', out, src], ok=ok)
        def changed(src, previous, request, *before, frontier=None):
            if src == out:
                src = where / (label+'-intermediate')
                shutil.copy2(out, src)
            sentinel = b'previous executable'
            out.write_bytes(sentinel)
            out.chmod(0o755)
            result = edit(src, '--print-interpreter', *before, '--set-interpreter', str(request), ok=False)
            if result.returncode:
                assert label == 'compact' and frontier and result.stderr and out.read_bytes() == sentinel, result
                print(f'Interpreter {frontier} remains outside compact admission: {result.stderr.strip()}')
                return
            assert (result.stdout, result.stderr) == (str(previous)+'\n', ''), result
            literal = os.fsencode(request) + b'\0'
            assert views(out)[:2] == (literal, literal)
            assert run([editor,'--print-interpreter',out]).stdout == str(request)+'\n'
            process(out, request)
            repeated = where / (label+'-repeated')
            run([editor, '--set-interpreter', str(request), '--output', repeated, out])
            assert repeated.read_bytes() == out.read_bytes()
            process(repeated, request)
            saved = request.rename(where/'withdrawn')
            try:
                missing(repeated, errno.ENOENT)
            finally:
                saved.rename(request)
        changed(source, original, original)
        assert out.read_bytes() == initial
        changed(source, original, equal, '--set-interpreter', str(where/'missing'))
        changed(out, equal, short)
        changed(source, original, long)
        assert run([editor, '--print-interpreter', split]).stdout == str(original)+'\n'
        assert run([editor, '--print-interpreter', invalid]).stdout == str(short)+'\n'
        if label == 'upstream':
            edit(split, '--set-interpreter', str(original))
            assert out.read_bytes() == split.read_bytes()
            process(out, equal)
            changed(split, original, short)
        else:
            changed(split, original, original, frontier='split')
            changed(split, original, short, frontier='split')
            changed(invalid, short, short, frontier='invalid final NUL')
        assert source.read_bytes() == initial

    interpreter_objects(reference, compact, where, long, host[:-1], run, sections, views, scanner)
    if os.sysconf('SC_PAGE_SIZE') == 4096:
        shadowed_alias(compact, where, original, equal, run)


def shadowed_alias(editor, where, original, equal, run):
    """An ELF page can have a later file origin even when its nominal LOADs are disjoint."""
    a, b = where/'map-A', where/'map-B'
    guest = where/'map-probe'
    lookup = Path(__file__).resolve().parents[2]/'research/production-cli-parity/interpreter-path/glibc-loader-alias/lookup.c'
    run(['cc', '-fuse-ld=bfd', '-fPIE', '-pie', '-Wl,--build-id,-z,noseparate-code,-z,max-page-size=65536',
         f'-Wl,--dynamic-linker={a}', lookup, '-ldl', '-o', guest])
    original_data = guest.read_bytes()
    phoff, rows = headers(guest)
    first = next(p for p in rows if p[0] == 1)
    interp, = [p for p in rows if p[0] == 3]
    assert first[2:4] == (0, 0) and first[5] < 4095 and min(p[3] for p in rows if p[0] == 1 and p != first) >= 8192
    offset = (len(original_data)+4095)//4096*4096
    for va in [4095, 8191]:
        table = rows.copy()
        table.remove(next(p for p in table if p[0] == 4))
        table.insert(table.index(first)+1, (1, first[1], offset+4095, va, va, 1, 1, 4096))
        data = bytearray(original_data)
        data[phoff:phoff+56*len(table)] = b''.join(struct.pack('<II6Q', *p) for p in table)
        data.extend(bytes(offset-len(data)) + data[:4096])
        guest.write_bytes(data)
        a.symlink_to(original)
        b.symlink_to(equal)
        # lookup.c withdraws B before querying glibc, so inode lookup cannot rescue the name.
        assert run([guest, a, b], env={'LC_ALL':'C'}).stdout.splitlines() == ['loaded','absent']
        out = where/'shadow-output'
        out.write_bytes(b'sentinel')
        out.chmod(0o755)
        edited = run([editor, '--set-interpreter', b, '--output', out, guest], ok=False)
        if va == 4095:
            assert edited.returncode and out.read_bytes() == b'sentinel', edited
            data[interp[2]:interp[2]+interp[5]] = os.fsencode(b)+b'\0'
            out.write_bytes(data)  # Supplied file-only edit for the competing interpretation.
        else:
            assert edited.returncode == 0, edited
        a.unlink()
        b.symlink_to(equal)
        assert run([editor, '--print-interpreter', out]).stdout == str(b)+'\n'
        aliases = run([out, a, b], env={'LC_ALL':'C'}).stdout.splitlines()
        assert aliases == (['loaded','absent'] if va == 4095 else ['absent','loaded'])


def interpreter_objects(reference, compact, where, request, host, run, sections, views, scanner):
    """An exported object in .interp retains its own address and byte value."""
    import sys
    def objects(file, n):
        return symbol_bytes(file, '__invoke_dynamic_linker__', n, 'tail_probe', 1)
    repo = Path(__file__).resolve().parents[2]
    body = (repo/'tests/foo.c').read_text() + '\nint bar(void) { return 0; }\nunsigned char tail_probe;\n'
    paths = ['/foo/bar']
    tool = shutil.which('nix-store')
    if tool and Path(tool).resolve().is_relative_to('/nix/store'):
        package = Path('/nix/store')/Path(tool).resolve().parts[3]
        refs = run([tool, '-qR', package], ok=False)
        for row in refs.stdout.splitlines() if refs.returncode == 0 else []:
            loader = Path(row)/'lib'/Path(os.fsdecode(host)).name
            if loader.is_file():
                paths.append(str(loader))
                break
    for no, path in enumerate(paths):
        original = os.fsencode(path) + b'\0'
        n = len(original)
        src = where/f'package-object-{no}.so'
        run(['cc', '-fuse-ld=bfd', '-shared', '-fPIC', '-Wl,--build-id=none', '-o', src, '-x', 'c', '-'],
            data=body.replace('"/foo/bar"', json.dumps(path)))
        assert views(src)[:2] == (original, original) and objects(src, n) == original+b'\0'
        initial = src.read_bytes()
        assert initial.count(original) == 1 and n < len(os.fsencode(request))+1
        for label, editor, extra in [('upstream', reference, []), ('no-clobber', reference, ['--no-clobber-old-sections']),
                                      ('compact', compact, [])]:
            out = where/f'{label}-object-{no}.so'
            run([editor, *extra, '--set-interpreter', request, '--output', out, src])
            new = os.fsencode(request)+b'\0'
            assert views(out)[:2] == (new, new)
            observed = objects(out, n)
            assert observed == (b'Z'*n if label == 'upstream' else original) + b'\0'
            assert (original in out.read_bytes()) == (label != 'upstream')
        if no:
            # An actual store hash still occurs in the compact output because the exported object uses it.
            key = Path(path).parts[3].split('-',1)[0].encode()
            assert len(key) == 32 and key in out.read_bytes()
            def reference_read(file, present):
                if scanner:
                    found = run([scanner, file, Path(path).parts[3]]).stdout.splitlines()
                    assert found == ([key.decode()] if present else [])
            reference_read(src, True)
            reference_read(out, True)
            # Unnamed assembly bytes in the same kind of section have no exported object.
            assembly = where/'unowned.S'
            assembly.write_text('.section .interp,"a"\n.asciz '+json.dumps(path)+'\n.section .note.GNU-stack,""\n')
            unowned = where/'unowned.so'
            run(['cc', '-fuse-ld=bfd', '-fPIC', '-shared', '-nostdlib', '-Wl,--build-id=none',
                 '-x', 'c', '-', '-x', 'assembler', assembly, '-o', unowned], data='int answer(void){return 42;}')
            assert views(unowned)[:2] == (original, original) and unowned.read_bytes().count(key) == 1
            for editor in [reference, compact]:
                run([editor, '--set-interpreter', request, '--output', out, unowned])
                assert views(out)[:2] == (new, new) and key not in out.read_bytes()
                reference_read(out, False)
                run([sys.executable, '-c', 'import ctypes, sys; assert ctypes.CDLL(sys.argv[1]).answer() == 42', out])
        else:
            # Exercise the same owned source at two smaller widths as well.
            for spelling in ['/bar/baz', '/ld']:
                resized = where/'resized-object.so'
                run([compact, '--set-interpreter', spelling, '--output', resized, src])
                assert views(resized)[:2] == ((spelling.encode()+b'\0'),)*2
                assert objects(resized, n) == original+b'\0'
            pos = next(p[3] for p in headers(out)[1] if p[0] == 3)
            alias = where/'tail-object.so'
            alias.write_bytes(address_of_object(initial, b'tail_probe', pos, sections))
            assert objects(alias, n) == original+b'\0'
            unchecked = where/'unchecked-tail.so'
            unchecked.write_bytes(address_of_object(out.read_bytes(), b'tail_probe', pos, sections))
            assert objects(unchecked, n) == original+b'/'
            upstream = where/'upstream-tail.so'
            run([reference, '--set-interpreter', request, '--output', upstream, alias])
            assert views(upstream)[:2] == (new, new) and objects(upstream, n) == b'Z'*n + b'\0'
            run([compact, '--set-interpreter', request, '--output', out, alias])
            assert views(out)[:2] == (new, new) and objects(out, n) == original+b'\0'

    if os.sysconf('SC_PAGE_SIZE') == 4096:
        object_page_alias(compact, where, run, sections, views)


def symbol_bytes(file, *pairs):
    import sys
    read = """import ctypes, sys
so = ctypes.CDLL(sys.argv[1])
args = iter(sys.argv[2:])
sys.stdout.buffer.write(b''.join(bytes((ctypes.c_ubyte * int(n)).in_dll(so, name)) for name,n in zip(args,args)))
"""
    return subprocess.check_output([sys.executable, '-c', read, file, *map(str,pairs)])


def address_of_object(image, name, va, sections):
    data = bytearray(image)
    tables = sections(data)[2]
    count = 0
    for s in tables:
        if s[1] not in (2, 11):
            continue
        names = tables[s[6]]
        for at in range(s[4], s[4]+s[5], s[9]):
            ix, = struct.unpack_from('<I', data, at)
            if data[names[4]+ix:names[4]+ix+len(name)+1] == name+b'\0':
                struct.pack_into('<Q', data, at+8, va)
                count += 1
    assert count == 2
    return data


def object_page_alias(editor, where, run, sections, views):
    """A one-byte LOAD maps a whole file page; dlsym reaches the registered object in that page."""
    src = where/'page-object.so'
    run(['cc', '-fuse-ld=bfd', '-shared', '-fPIC', '-Wl,-z,max-page-size=65536,-z,noseparate-code',
         '-o', src, '-x', 'c', '-'], data=r'''asm(".pushsection .interp,\"a\"\n.asciz \"/foo/bar\"\n.popsection");
char watched[9] = "abcdefgh";''')
    original = src.read_bytes()
    phoff, rows = headers(src)
    pi, = [i for i,r in enumerate(rows) if r[0] == 0x6474e551]  # PT_GNU_STACK slot
    interp, = [r for r in rows if r[0] == 3]
    at, n = interp[2], interp[5]
    assert 1 < at and at+n <= 4096 and n == 9
    # Separate virtual page, past every original LOAD. Both variants have
    # identical virtual extents and symbol values; only the file offset differs.
    end = max(r[3]+r[6] for r in rows if r[0] == 1)
    base = (end//65536+2)*65536
    image = address_of_object(original.ljust(65536+at+n,b'\0'), b'watched', base+at, sections)
    for file_page in [0, 65536]:
        struct.pack_into('<II6Q',image,phoff+56*pi,1,4,file_page+1,base+1,base+1,1,1,65536)
        src.write_bytes(image)
        registered = bytes(image[file_page+at:file_page+at+n])
        assert (registered == b'/foo/bar\0') == (file_page == 0)
        assert symbol_bytes(src,'watched',n) == registered
        supplied = where/'page-object-inplace.so'
        data = image.copy()
        data[at:at+n] = b'/bar/baz\0'
        supplied.write_bytes(data)
        assert symbol_bytes(supplied,'watched',n) == (b'/bar/baz\0' if file_page == 0 else registered)
        out = where/'page-object-edited.so'
        run([editor,'--set-interpreter','/bar/baz','--output',out,src])
        assert views(out)[:2] == (b'/bar/baz\0',)*2 and symbol_bytes(out,'watched',n) == registered
