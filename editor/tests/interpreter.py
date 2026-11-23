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


def check(reference, compact, work, run, sections, *, require_resize=False):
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
                if frontier in ('shorter', 'longer'):
                    assert not require_resize, result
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
        changed(source, original, original)
        assert out.read_bytes() == initial
        changed(source, original, equal, '--set-interpreter', str(where/'missing'))
        equal.rename(where/'withdrawn')
        missing(out, errno.ENOENT)
        (where/'withdrawn').rename(equal)
        changed(out, equal, short, frontier='shorter')
        changed(source, original, long, frontier='longer')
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
