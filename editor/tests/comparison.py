"""Compare the compact file editor with pinned upstream and the native ELF loader (Linux ELF64 LSB)."""
import argparse
import deletion
import resolution_note
import rename
import package_options
import nodeflib_formats
import named_paths
import prepend
import dynamic_objects
import interpreter
import soname
import page_size
import path_consumers
import foreign_formats
import foreign_readers
import armhf_prefix
import i386_paths
import debug_permissions
import startup_words
import stack
import relocated_package
import program_headers
import runtime_symbols
import os
from pathlib import Path
import re
import struct
import subprocess
import tempfile

UPSTREAM = '2b4b49d36b62690860414dd127f567be4f1f3208'
OLD, NEW = 'libfirst.so', 'libreplacement-long.so'
ENV = {k: v for k, v in os.environ.items() if k not in ('LD_LIBRARY_PATH', 'LD_PRELOAD', 'PATCHELF_DEBUG')}
ENV['LC_ALL'] = 'C'


def run(argv, *, data=None, env=ENV, ok=True, cwd=None, text=True):
    result = subprocess.run(argv, input=data, capture_output=True, text=text, env=env, cwd=cwd)
    if ok and result.returncode:
        raise AssertionError(f'{argv}\n{result.stdout}{result.stderr}')
    return result


def upstream(work):
    src = work / 'upstream'
    src.mkdir()
    repo = Path(__file__).resolve().parents[2]
    for name in ('patchelf.cc', 'patchelf.h', 'elf.h'):
        (src / name).write_bytes(subprocess.check_output(['git', '-C', repo, 'show', f'{UPSTREAM}:src/{name}']))
    binary = src / 'patchelf'
    run(['c++', '-std=c++17', '-O0', '-D_FILE_OFFSET_BITS=64', src / 'patchelf.cc', '-o', binary])
    return binary


def library(out, body, *flags):
    run(['cc', '-fuse-ld=bfd', '-shared', '-fPIC', '-nostdlib', '-x', 'c', '-', '-x', 'none',
         '-Wl,--build-id=none', *flags, '-o', out], data=body)


def libraries(work):
    old, new = work / 'old', work / 'new'
    old.mkdir()
    new.mkdir()
    for where, name, value in [(old, OLD, 17), (new, NEW, 29)]:
        library(where / name, f'int package_value(void) {{ return {value}; }}', f'-Wl,-soname,{name}')
    library(old / 'libkeep.so', 'int keep(void) { return 5; }', '-Wl,-soname,libkeep.so')
    for name, extra in [('original', False), ('stored', True)]:
        path = f'{old}:{new}' + (f':{work}/unused/{NEW}' if extra else '')
        body = ('extern int keep(void); ' if extra else '') + 'extern int package_value(void);'
        body += 'int observe(void) { return package_value()' + (' + keep()' if extra else '') + '; }'
        library(work / name, body, '-Wl,-soname,libguest.so', '-Wl,--enable-new-dtags', f'-Wl,-rpath,{path}',
                '-Wl,--no-as-needed', '-L' + str(old), '-lfirst', *(['-lkeep'] if extra else []))
    run(['cc', '-x', 'c', '-', '-o', work / 'load', '-ldl'], data=r"""
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
    void *handle = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (!handle) { fprintf(stderr, "%s\n", dlerror()); return 1; }
    int (*value)(void) = (int (*)(void)) dlsym(handle, "observe");
    if (!value) { fprintf(stderr, "%s\n", dlerror()); return 2; }
    printf("%d\n", value());
    return 0;
}""")


def sections(data):
    assert data[:6] == b'\x7fELF\x02\x01', 'test requires ELF64 little endian'
    shoff, = struct.unpack_from('<Q', data, 40)
    entsize, count = struct.unpack_from('<HH', data, 58)
    sections = [struct.unpack_from('<IIQQQQIIQQ', data, shoff+i*entsize) for i in range(count)]
    return shoff, entsize, sections


def dynamic(data):
    """Locate the GNU fixture's section-linked string pool and live dynamic operands."""
    shoff, entsize, rows = sections(data)
    table, = (s for s in rows if s[1] == 6)
    linked = rows[table[6]]
    words = {}
    for off in range(table[4], table[4]+table[5], table[9]):
        tag, = struct.unpack_from('<Q', data, off)
        if tag == 0:
            break
        words.setdefault(tag, []).append(off+8)
    return data[linked[4]:linked[4]+linked[5]], words, shoff + table[6]*entsize


def retired_object(reference, compact, work):
    src, out = work/'shared-path', work/'moved-path'
    old, new = b'a_symbol_name\0', '$ORIGIN/much-longer-private-path'
    library(src, 'char a_symbol_name[4]; int observe(void){return a_symbol_name[0];}',
            '-Wl,--disable-new-dtags,-rpath=a_symbol_name')
    data = bytearray(src.read_bytes())
    rows = sections(data)[2]
    pool, words, _ = dynamic(data)
    index, = struct.unpack_from('<Q',data,words[15][0])
    assert pool[index:index+len(old)] == old
    sym = next(row for row in rows if row[1] == 11)
    record = sym[4] + sym[9] * rename.symbol_names(src, sections).index('a_symbol_name')
    linked = rows[sym[6]]
    offset = linked[4] + index
    for width in (4,14):
        struct.pack_into('<HQQ',data,record+6,sym[6],linked[3]+index,width)
        src.write_bytes(data)
        assert run([work/'load',src]).stdout == '97\n'
        for tool in (reference,compact):
            for flags in ([],['--no-clobber-old-sections']):
                run([tool,*flags,'--set-rpath',new,'--output',out,src])
                window = out.read_bytes()[offset:offset+len(old)]
                if flags or (tool == compact and width == len(old)):
                    assert window == old
                elif tool == compact:
                    assert window[:width] == old[:width] and window != old
                assert run([work/'load',out]).stdout == f'{window[0]}\n'
                assert run([tool,'--print-rpath',out]).stdout == new+'\n'


def dash_filenames(reference, compact, work):
    data = (work / 'original').read_bytes()
    for name in ('-provider.so', '--', os.fsdecode(b'-\xff.so')):
        (work / name).write_bytes(data)
        for tool in (reference, compact):
            result = run([tool, '--print-soname', name, '-absent.so'], cwd=work, ok=False, text=False)
            assert result.returncode == 1 and result.stdout == b'libguest.so\n'
            assert b'-absent.so' in result.stderr
            short = run([tool, name, '--set-rpath'], cwd=work, ok=False, text=False)
            assert short.returncode == 1 and not short.stdout and short.stderr == b'patchelf: missing argument\n'


def no_sort(reference, compact, work):
    source = work / 'original'
    def roster(data):
        table = sections(data)[2]
        names = table[struct.unpack_from('<H', data, 62)[0]]
        labels = [data[names[4]+row[0]:].split(b'\0', 1)[0] for row in table]
        start, = struct.unpack_from('<Q', data, 32)
        stride, count = struct.unpack_from('<HH', data, 54)
        rows = [struct.unpack_from('<IIQQ', data, start+i*stride) for i in range(count)]
        return labels, [(t, va if t == 1 else None) for t, _, _, va in rows]
    original = source.read_bytes()
    names, programs = roster(original)
    path = str(work/'old') + ':/' + 'r'*10000
    for binary in (reference, compact):
        out = work/'order.so'
        for flags in ([], ['--no-sort']):
            run([binary, *flags, '--set-rpath', path, '--output', out, source])
            data = out.read_bytes()
            assert run([binary, '--print-rpath', out]).stdout == path+'\n'
            assert run([work/'load', out]).stdout == '17\n' and source.read_bytes() == original
            labels, rows = roster(data)
            if flags or binary == compact:
                assert labels == names and [r for r in rows if r in programs] == programs
            else:
                assert labels != names or [r for r in rows if r in programs] != programs
            if not flags:
                unflagged = data
            elif binary == compact:
                assert data == unflagged


def retained_suffix(source, dest, old, new):
    data = bytearray(source.read_bytes())
    pool, words, _ = dynamic(data)
    rpath, = struct.unpack_from('<Q', data, words[29][0])
    suffix = rpath + len(os.fsencode(old)) + 1
    assert pool[suffix:].split(b'\0', 1)[0] == os.fsencode(new)
    struct.pack_into('<Q', data, words[14][0], suffix)
    dest.write_bytes(data)


def readelf(file):
    result = run(['readelf', '-Whd', file])
    assert not result.stderr, result.stderr
    def values(tag):
        return re.findall(r'\(' + tag + r'\)\s+[^\n]*?\[([^]]*)\]', result.stdout)
    return values('NEEDED'), values('RUNPATH'), values('SONAME'), re.search(r'OS/ABI:\s+(.+)', result.stdout)[1]


def exercise(binary, fixtures, work):
    old, new = fixtures / 'old', fixtures / 'new'
    original, stored = fixtures / 'original', fixtures / 'stored'
    runpath = f'{old}:{new}'
    queries = ['--print-needed', '--print-rpath', '--print-os-abi']
    replace = ['--replace-needed', OLD, NEW]
    snapshots = []

    def view(file, names, path, abi='System V', soname='libguest.so'):
        contents = file.read_bytes()
        expected = '\n'.join([abi, path, *names]) + '\n'
        result = run([binary, *queries, file])
        assert (result.stdout, result.stderr) == (expected, ''), (binary, file, result, expected)
        got_names, paths, sonames, header = readelf(file)
        assert (got_names, paths, sonames) == (names, [path], [soname]), (file, got_names, paths, sonames)
        assert header in ({'UNIX - System V'} if abi == 'System V' else {'UNIX - GNU', 'UNIX - Linux'}), header
        assert file.read_bytes() == contents
        snapshots.append((expected, header, tuple(sonames)))

    def edit(label, src, args, stdout=''):
        dst = work / label
        original_bytes = src.read_bytes()
        dst.write_bytes(b'previous output')
        result = run([binary, *args, '--output', dst, src])
        assert (result.stdout, result.stderr) == (stdout, ''), (binary, label, result, stdout)
        assert dst.read_bytes().startswith(b'\x7fELF') and src.read_bytes() == original_bytes
        snapshots.append(result.stdout)
        return dst

    def load(file, expected, directory=None):
        env = ENV if directory is None else {**ENV, 'LD_LIBRARY_PATH': str(directory)}
        result = run([fixtures / 'load', file], env=env, ok=False)
        if expected is None:
            assert result.returncode == 1 and NEW in result.stderr and not result.stdout, (file, result)
        else:
            assert (result.returncode, result.stdout, result.stderr) == (0, f'{expected}\n', ''), (file, result)
        snapshots.append((result.returncode, result.stdout))

    view(original, [OLD], runpath)
    load(original, 17)
    refused = work / 'refused'
    refused.write_bytes(b'keep')
    before = original.read_bytes()
    failure = run([binary, *queries, '--set-os-abi', 'weird', '--output', refused, original], ok=False)
    observed = failure.returncode, failure.stdout, failure.stderr
    assert observed == (1, 'System V\n', 'patchelf: unrecognized OS ABI\n'), observed
    assert refused.read_bytes() == b'keep' and original.read_bytes() == before
    snapshots.append(observed)
    abi = edit('abi', original, ['--set-os-abi', 'GNU', '--print-os-abi'], 'System V\n')
    assert abi.read_bytes() == original.read_bytes()[:7] + b'\x03' + original.read_bytes()[8:]
    view(abi, [OLD], runpath, 'Linux')
    load(abi, 17)

    assert NEW.encode()+b'\0' not in dynamic(original.read_bytes())[0]
    renamed = edit('longer', original, replace)
    view(renamed, [NEW], runpath)
    load(renamed, 29)
    stored_path = f'{runpath}:{fixtures}/unused/{NEW}'
    assert NEW.encode()+b'\0' in dynamic(stored.read_bytes())[0]
    view(stored, [OLD,'libkeep.so'], stored_path)
    load(stored, 22)
    shared = edit('stored', stored, replace)
    view(shared, [NEW,'libkeep.so'], stored_path)
    load(shared, 34)

    shrunk = edit('shrunk', original, ['--shrink-rpath'])
    view(shrunk, [OLD], str(old))
    load(shrunk, 17)
    prefix = edit('prefix', original, ['--allowed-rpath-prefixes', str(new), '--shrink-rpath'])
    view(prefix, [OLD], '')
    load(prefix, 17, old)

    appended = edit('appended', original, ['--print-rpath', '--add-rpath', 'ignored', '--add-rpath', 'tail'], runpath+'\n')
    view(appended, [OLD], runpath+':tail')
    # A mode change can be requested while the path spelling stays the same.
    legacy = edit('legacy', original, ['--force-rpath', '--set-rpath', runpath])
    def path_mode(file, tag, text):
        _, active, _ = dynamic(file.read_bytes())
        assert len(active[tag]) == 1 and (15 if tag == 29 else 29) not in active
        assert run([binary, '--print-rpath', file]).stdout == text+'\n'
        load(file, 17)
    path_mode(legacy, 15, runpath)
    path_mode(edit('legacy-shrink', legacy, ['--force-rpath', '--shrink-rpath']), 15, str(old))
    path_mode(edit('converted-shrink', legacy, ['--shrink-rpath']), 29, str(old))
    path_mode(edit('converted-add', legacy, ['--add-rpath', 'tail']), 29, runpath+':tail')
    view(edit('empty-tail', original, ['--add-rpath', '']), [OLD], runpath+':')
    empty = edit('empty-path', original, ['--set-rpath', ''])
    for flag in ('--set-rpath', '--add-rpath'):
        absent = edit('absent' + flag, old / 'libkeep.so', [flag, ''])
        assert readelf(absent)[1] == []
    restored = edit('from-empty', empty, ['--add-rpath', str(old)])
    view(restored, [OLD], str(old))
    load(restored, 17)
    # No Unicode or line trimming at the @file boundary, including the final newline in the operand.
    raw = os.fsencode(old) + b':/raw/\xff\n'
    operand = work / 'operand'
    operand.write_bytes(raw)
    out = edit('raw-set', original, ['--print-rpath', '--set-rpath', '@'+str(operand)], runpath+'\n')
    raw_print = subprocess.run([binary, '--print-rpath', out], env=ENV, capture_output=True, check=True)
    pool, words, _ = dynamic(out.read_bytes())
    at, = struct.unpack_from('<Q', out.read_bytes(), words[29][0])
    assert (raw_print.stdout, raw_print.stderr) == (raw+b'\n', b'') and pool[at:at+len(raw)+1] == raw+b'\0'
    load(out, 17)
    mixed = edit('shrink-set', original, ['--set-rpath', 'ignored', '--shrink-rpath'])
    view(mixed, [OLD], str(old))
    conflict = run([binary, '--print-rpath', '--set-rpath', 'x', '--add-rpath', 'y',
                    '--output', refused, original], ok=False)
    assert (conflict.returncode, conflict.stdout, conflict.stderr) == (1, '', 'patchelf: --set-rpath option not allowed with --add-rpath\n')
    assert refused.read_bytes() == b'keep' and original.read_bytes() == before

    # Queries run in upstream's fixed order. SHRINK sees the original NEEDED.
    combined = edit('combined', original, [*queries, *replace, '--shrink-rpath', '--set-os-abi', 'GNU'],
                    f'System V\n{runpath}\n{OLD}\n')
    view(combined, [NEW], str(old), 'Linux')
    load(combined, None)
    load(combined, 29, new)
    second = edit('second', renamed, ['--shrink-rpath'])
    view(second, [NEW], str(new))
    load(second, 29)

    alias = work / 'alias'
    retained_suffix(original, alias, old, new)
    view(alias, [OLD], runpath, soname=str(new))
    load(alias, 17)
    kept = edit('kept', alias, ['--shrink-rpath'])
    view(kept, [OLD], str(old), soname=str(new))
    load(kept, 17)

    # Turn SONAME into an earlier RUNPATH aliasing the old NEEDED spelling.
    duplicate = work / 'duplicate-paths'
    data = bytearray(original.read_bytes())
    _, words, _ = dynamic(data)
    needed, = struct.unpack_from('<Q', data, words[1][0])
    assert words[14][0] < words[29][0]
    struct.pack_into('<QQ', data, words[14][0]-8, 29, needed)
    duplicate.write_bytes(data)
    paths = [OLD, runpath]
    assert readelf(duplicate)[:3] == ([OLD], paths, [])
    load(duplicate, 17)
    printed = f'System V\n{runpath}\n{OLD}\n'
    query = run([binary, *queries, duplicate])
    assert (query.stdout, query.stderr) == (printed, '') and duplicate.read_bytes() == data
    copied = edit('duplicate-query', duplicate, queries, printed)
    assert copied.read_bytes() == data
    changed = edit('duplicate-renamed', duplicate, replace)
    assert readelf(changed)[:3] == ([NEW], paths, [])
    assert run([binary, '--print-rpath', changed]).stdout == runpath + '\n'
    load(changed, 29)
    return snapshots


def earlier_section(path, source, header, raw):
    """Keep the linked and loaded inputs while placing an independently named header first."""
    data = bytearray(source)
    shoff, stride, rows = sections(data)
    row = list(header)
    data.extend(bytes(-len(data) % 8))
    row[4:6] = len(data), len(raw)
    data.extend(raw)
    data.extend(bytes(-len(data) % 8))
    table = bytearray(data[shoff:shoff+stride*len(rows)])
    table.extend(table[stride:2*stride])
    struct.pack_into('<IIQQQQIIQQ', table, stride, *row)
    struct.pack_into('<Q', data, 40, len(data))
    struct.pack_into('<H', data, 60, len(rows)+1)
    path.write_bytes(data+table)
    return path


def path_listing(reference, compact, work):
    data = (work/'original').read_bytes()
    pool, words, _ = dynamic(data)
    _, _, rows = sections(data)
    dyn, = [s for s in rows if s[1] == 6]
    strings = rows[dyn[6]]
    names = rows[struct.unpack_from('<H',data,62)[0]]
    dep, path = [struct.unpack_from('<Q',data,words[k][0])[0] for k in (1,29)]
    old = pool[path:].split(b'\0',1)[0]
    second = work/'path-provider'
    second.mkdir()
    library(second/OLD,'int package_value(void){return 77;}', '-Wl,-soname,'+OLD)
    def renamed(row):
        changed = bytearray(data)
        changed[names[4]+row[0]+1] = ord('x')
        return changed
    def table(name, pairs, kind=1, source=data):
        header = list(dyn)
        header[1] = kind
        return earlier_section(work/name,source,header,b''.join(struct.pack('<QQ',*r) for r in pairs))
    mixed = table('mixed-paths',[(15,path),(29,path),(15,len(pool)),(14,len(pool)),(29,dep),(1,dep)])
    bad = table('invalid-before-runpath',[(15,len(pool)),(29,path)])
    silent = table('memory-without-pool',[(1,dep)],8,renamed(strings))
    for name,raw in [('same',pool),('other',pool.replace(old,b'Q'*len(old)))]:
        copy = earlier_section(work/('path-pool-'+name),data,strings,raw)
        assert run([work/'load',copy]).stdout == '17\n'
        expected = os.fsdecode(raw[path:].split(b'\0',1)[0])+'\n'
        for tool in (reference,compact):
            assert run([tool,'--print-rpath',copy]).stdout == expected
            out = work/'path-owner-output'
            for flags in ([],['--print-rpath']):
                out.write_bytes(b'prior')
                p = run([tool,*flags,'--set-rpath',second,'--output',out,copy],ok=False)
                assert p.stdout == (expected if flags else '')
                if tool == reference:
                    assert not p.returncode and run([tool,'--print-rpath',out]).stdout == str(second)+'\n'
                    assert run([work/'load',out]).stdout == '17\n'
                else:
                    assert p.returncode and out.read_bytes() == b'prior'
    for tool in (reference,compact):
        out = work/'named-path-output'
        assert run([tool,'--print-rpath',mixed]).stdout == OLD+'\n'
        failure = run([tool,'--print-os-abi','--print-rpath',bad],ok=False)
        assert failure.returncode and failure.stdout == 'System V\n' and 'index out of bounds' in failure.stderr
        for flags in ([],['--print-rpath'],['--print-rpath','--print-needed']):
            for row in (dyn,strings):
                missing = work/'unnamed-path-input'
                missing.write_bytes(renamed(row))
                out.write_bytes(b'prior')
                p = run([tool,*flags,'--set-rpath',second,'--output',out,missing],ok=False)
                assert p.returncode and not p.stdout and 'cannot find section' in p.stderr and out.read_bytes()==b'prior'
        for flags in ([],['--print-rpath']):
            assert run([tool,*flags,'--set-rpath',second,'--output',out,silent]).stdout == ''
            assert out.read_bytes() == silent.read_bytes()
            p = run([tool,*flags,'--set-rpath',second,'--output',out,work/'original'])
            assert p.stdout == (os.fsdecode(old)+'\n' if flags else '')
            assert run([work/'load',out]).stdout == '77\n'
            if flags: assert out.read_bytes() == bare
            else: bare = out.read_bytes()


def needed_listing(reference, compact, work):
    original = (work / 'stored').read_bytes()
    pool, words, _ = dynamic(original)
    first, keep = [struct.unpack_from('<Q', original, off)[0] for off in words[1]]
    _, _, rows = sections(original)
    table, = [s for s in rows if s[1] == 6]

    def shadow(name, header, raw):
        path = earlier_section(work/name,original,header,raw)
        assert run([work / 'load', path]).stdout == '22\n'
        return path

    def cells(*pairs):
        return b''.join(struct.pack('<QQ', *row) for row in pairs)

    alt = shadow('needed-names', rows[table[6]], pool.replace(OLD.encode(), b'libother.so'))
    ordered = cells((1,keep),(15,len(pool)),(1,first),(1,keep))
    exhausted = shadow('needed-exhausted', table, ordered+b'partial!')
    stopped = shadow('needed-stopped', table, ordered+cells((0,123),(1,len(pool))))
    invalid = shadow('needed-late-error', table, cells((1,0),(1,first),(1,len(pool))))
    normal = OLD+'\nlibkeep.so\n'
    repeated = 'libkeep.so\n'+normal
    for label, tool in [('reference', reference), ('compact', compact)]:
        for source, expected in [(alt,'libother.so\nlibkeep.so\n'),(exhausted,repeated),(stopped,repeated)]:
            before = source.read_bytes(), source.stat().st_mtime_ns
            assert run([tool,'--print-needed',source]).stdout == expected
            assert (source.read_bytes(), source.stat().st_mtime_ns) == before
        dest = work / ('needed-changed-'+label)
        result = run([tool,'--print-needed','--replace-needed', OLD, NEW, '--output',dest,work/'stored'])
        assert result.stdout == normal
        assert run([tool,'--print-needed',dest]).stdout == NEW+'\nlibkeep.so\n'
        assert run([work/'load',dest]).stdout == '34\n'
        first_file = work / ('needed-first-'+label)
        first_file.write_bytes(original)
        before = invalid.read_bytes(), invalid.stat().st_mtime_ns
        result = run([tool,'--print-needed','--set-os-abi','Linux',first_file,invalid],ok=False)
        assert result.returncode and result.stdout == normal+'\n'+OLD+'\n', result
        assert 'string table index out of bounds' in result.stderr
        assert first_file.read_bytes()[7] == 3 and original[7] != 3
        assert (invalid.read_bytes(), invalid.stat().st_mtime_ns) == before
        dest.write_bytes(b'already published')
        result = run([tool,'--print-needed','--output',dest,invalid],ok=False)
        assert result.returncode and result.stdout == '\n'+OLD+'\n'
        assert dest.read_bytes() == b'already published'


def split_owners(upstream_editor, compact, work):
    # Section tools observe the copied pool. The loader still follows the original DT_STRTAB.
    original = bytearray((work / 'original').read_bytes())
    pool, words, linked_header = dynamic(original)
    idx, = struct.unpack_from('<Q', original, words[1][0])
    assert pool[idx:].split(b'\0', 1)[0] == OLD.encode()
    struct.pack_into('<Q', original, linked_header+24, len(original))
    pool[idx:idx+len(OLD)] = b'libother.so'
    source, dest = work / 'split', work / 'refused'
    source.write_bytes(original+pool)
    assert run([upstream_editor, '--print-needed', source]).stdout == 'libother.so\n'
    assert readelf(source)[0] == ['libother.so']
    assert run([work / 'load', source]).stdout == '17\n'
    args = ['--replace-needed', 'libother.so', NEW, '--output', dest, source]
    run([upstream_editor, *args])
    assert readelf(dest)[0] == [NEW] and run([work / 'load', dest]).stdout == '29\n'
    dest.write_bytes(b'unchanged')
    failed = run([compact, *args], ok=False)
    assert failed.returncode != 0 and failed.stderr and not failed.stdout, failed
    assert dest.read_bytes() == b'unchanged' and source.read_bytes() == original+pool


def versioned_replacement(reference, compact, work):
    where = work / 'versioned'
    where.mkdir()
    script = where / 'versions.map'
    script.write_text('CHECK_1 { global: package_value; local: *; };')
    for name, value in [(OLD, 17), (NEW, 29)]:
        library(where / name, f'int package_value(void) {{ return {value}; }}',
                f'-Wl,-soname,{name},--version-script={script}')
        assert readelf(where / name)[2] == [name]
    def view(file, provider, path, version, expected):
        needed, paths, sonames, _ = readelf(file)
        assert (needed, paths, sonames) == ([provider], [path], ['libguest.so'])
        versions = run(['readelf', '-WV', file]).stdout
        assert re.findall(r'\bFile: (\S+)', versions) == [provider]
        assert re.findall(r'\bName: (\S+)', versions) == [version]
        symbols = run(['readelf', '-W', '--dyn-syms', file]).stdout
        assert re.search(r'\bUND\s+package_value@'+version+r'\s', symbols) and re.search(r'\bobserve$', symbols, re.M)
        loaded = run([work / 'load', file], ok=False)
        if expected is None:
            assert loaded.returncode == 1 and version in loaded.stderr and not loaded.stdout, loaded
        else:
            assert (loaded.returncode, loaded.stdout, loaded.stderr) == (0, f'{expected}\n', ''), loaded

    for tail in (NEW, 'private_x', 'observe', 'CHECK_1'):
        source = where / ('guest-' + tail)
        path = f'{where}:/unused/{tail}'
        library(source, 'extern int package_value(void); int observe(void) { return package_value(); }',
                '-Wl,-soname,libguest.so', f'-Wl,-rpath,{path}', '-L' + str(where), '-lfirst')
        before = source.read_bytes()
        pool, words, header = dynamic(before)
        start, = struct.unpack_from('<Q', before, words[29][0])
        full = os.fsencode(path) + b'\0'
        assert before.count(full) == 1 and pool[start:start+len(full)] == full
        # GNU bfd merges suffixes. Check which real consumer shares the retiring terminator.
        _, _, rows = sections(before)
        syms, = (r for r in rows if r[1] == 11)
        need, = (r[4] for r in rows if r[1] == 0x6ffffffe)
        aux, = struct.unpack_from('<I', before, need+8)
        version_idx, = struct.unpack_from('<I', before, need+aux+8)
        symbol_indices = [struct.unpack_from('<I', before, i)[0] for i in range(syms[4], syms[4]+syms[5], syms[9])]
        last = start + len(full) - 1 - len(tail)
        assert (last in symbol_indices) == (tail == 'observe') and (version_idx == last) == (tail == 'CHECK_1')
        stored = tail == NEW
        assert (NEW.encode()+b'\0' in pool) == stored
        view(source, OLD, path, 'CHECK_1', 17)
        for label, binary in [('upstream', reference), ('compact', compact)]:
            dest = where / (label + '.out')
            flags = [] if stored else ['--shrink-rpath']
            run([binary, *flags, '--replace-needed', OLD, NEW, '--output', dest, source])
            broken = label == 'upstream' and tail == 'CHECK_1'
            view(dest, NEW, path if stored else str(where), 'XXXXXXX' if broken else 'CHECK_1', None if broken else 29)
            after = dest.read_bytes()
            active, _, new_header = dynamic(after)
            assert source.read_bytes() == before
            if not stored:
                assert struct.unpack_from('<Q', before, header+24) != struct.unpack_from('<Q', after, new_header+24)
                retained = label == 'upstream' and tail == 'observe'
                assert (full in after) == retained and (full in active) == retained, (label, tail)
                if label == 'compact' and tail in ('observe', 'CHECK_1'):
                    suffix = tail.encode() + b'\0'
                    old_at = struct.unpack_from('<Q', before, header+24)[0] + last
                    assert after[old_at:old_at+len(suffix)] == active[last:last+len(suffix)] == suffix


def store_hashes(reference, compact, work, scanner):
    # Nix detects an eligible store hash anywhere in the file, even without its directory name.
    hashes = ['1'*31+'a', '2'*31+'b']
    dead, live = (f'/nix/store/{h}-{name}' for h,name in zip(hashes, ['unused','live']))
    def scan(file):
        raw = file.read_bytes()
        found = [h for h in hashes if h.encode() in raw]
        if scanner is not None:
            actual = run([scanner, file, Path(dead).name, Path(live).name]).stdout.splitlines()
            assert sorted(actual) == sorted(found), (file, actual, found)
        return found

    path = f'{work}/old:{dead}:{live}'
    source, dest = work/'hash-source', work/'hash-result'
    library(source, 'extern int package_value(void); int observe(void) { return package_value(); }',
            '-Wl,-soname,libguest.so', f'-Wl,-rpath,{path}', '-L'+str(work/'old'), '-lfirst')
    private = source.read_bytes()
    pool, words, _ = dynamic(private)
    idx = struct.unpack_from('<Q', private, words[29][0])[0] + len(os.fsencode(path))-len(live)
    assert pool[idx:idx+len(live)+1] == live.encode()+b'\0'
    for shared in (False, True):
        data = bytearray(private)
        if shared:
            struct.pack_into('<Q', data, words[14][0], idx)
        source.write_bytes(data)
        assert scan(source) == hashes
        for binary in (reference, compact):
            run([binary, '--shrink-rpath', '--output', dest, source])
            assert readelf(dest)[:3] == ([OLD], [str(work/'old')], [live if shared else 'libguest.so'])
            assert run([work/'load', dest]).stdout == '17\n'
            found = scan(dest)
            expected = (hashes if binary == reference else hashes[1:]) if shared else []
            assert found == expected and source.read_bytes() == data, (binary, shared, found)


def executable_output(editor, work):
    src = work / 'returns43'
    run(['cc', '-x', 'c', '-', '-o', src], data='int main(void) { return 43; }')
    for mask in (0o022, 0o111):
        dest = work / f'exec-{mask:o}'
        args = [editor, '--set-os-abi', 'Linux', '--output', dest, src]
        subprocess.run(args, check=True, env=ENV, umask=mask)
        assert dest.stat().st_mode & 0o777 == 0o777 & ~mask
        if mask == 0o022:
            assert run([dest], ok=False).returncode == 43
        dest.chmod(0o640)
        subprocess.run(args, check=True, env=ENV, umask=0o077)
        assert dest.stat().st_mode & 0o777 == 0o640
        dest.unlink()


def installed_foreign(reference, compact, work):
    """Run upstream's prebuilt ELF using a supplied, ABI-matched guest libc."""
    repo = Path(__file__).resolve().parents[2]
    for arch, variable, qemu, loader in (
        ('i386', 'I386_SYSROOT', 'QEMU_I386', 'ld-linux.so.2'),
        ('armhf', 'ARMHF_SYSROOT', 'QEMU_ARM', 'ld-linux-armhf.so.3'),
    ):
        if not os.environ.get(variable) or not os.environ.get(qemu):
            print(f'Skipping {arch} glibc guest. Set {variable} and {qemu} to run it.')
            continue
        root = work / ('guest-'+arch)
        root.mkdir()
        (root/'lib').mkdir()
        for library in (loader, 'libc.so.6'):
            (root/'lib'/library).symlink_to(Path(os.environ[variable]).resolve()/'lib'/library)
            assert (root/'lib'/library).is_file()
        original = root/'original'
        data = subprocess.check_output(['git', '-C', repo, 'show', f'{UPSTREAM}:tests/no-rpath-prebuild/no-rpath-{arch}'])
        original.write_bytes(data)
        original.chmod(0o755)
        launch = [os.environ[qemu], '-L', root]
        assert run([*launch, original]).stdout == 'Hello world\n'
        requests = ['/ld']
        if arch == 'armhf':
            requests.append('/lib/ld-linux-aarch64.so.1')  # Same spelling as the host operand in the official test.
        for path in requests:
            alias = root/path[1:]
            for name, tool in [('reference',reference), ('compact',compact)]:
                dest = root/name
                alias.symlink_to(root/'lib'/loader)
                run([tool, '--page-size', '4096', '--set-interpreter', path, '--output', dest, original])
                assert run([tool,'--print-interpreter',dest]).stdout == path+'\n'
                assert run([*launch, dest]).stdout == 'Hello world\n'
                alias.unlink()
                missing = run([*launch, dest], ok=False)
                assert missing.returncode and original.read_bytes()==data

        if arch == 'armhf':
            requested = '/foo:/bar:/xxxxxxxxxxxxxxx'
            for name,tool in [('reference',reference),('compact',compact)]:
                path = run([tool,'--print-interpreter',tool]).stdout.rstrip('\n')
                alias = root/path.lstrip('/')
                alias.parent.mkdir(parents=True,exist_ok=True)
                if not alias.exists():
                    alias.symlink_to(root/'lib'/loader)
                dest = root/(name+'-combined')
                run([tool,'--page-size','4096','--set-interpreter',path,'--set-rpath',requested,
                     '--output',dest,original])
                assert run([tool,'--print-interpreter','--print-rpath',dest]).stdout == path+'\n'+requested+'\n'
                assert run([*launch,dest]).stdout == 'Hello world\n'


def response_extent(reference, compact, work):
    source, response, out = (work / n for n in ('original', 'path-operand', 'from-operand.so'))
    payload = b'$ORIGIN/old'
    response.write_bytes(payload)
    for tool in (reference, compact):
        for operand, data, path in [(f'@{response}', None, payload), ('@/dev/stdin', payload, b'')]:
            run([tool, '--set-rpath', operand, '--output', out, source], data=data, text=False)
            assert run([tool, '--print-rpath', out], text=False).stdout == path + b'\n'
            call = run([work / 'load', out], ok=False)
            assert (call.returncode, call.stdout) == ((0, '17\n') if path else (1, ''))


def identity_publication(reference, compact, work):
    source, file, mapping = (work / n for n in ('original', 'identity.so', 'identity.map'))
    old = 10**9
    for symbol, publish in ((None, True), ('package_value', True), (OLD, False)):
        args = ['--remove-needed', OLD, '--add-needed', OLD]
        if symbol:
            mapping.write_text(f'{symbol} {symbol}\n')
            args = ['--rename-dynamic-symbols', mapping]
        for tool in (reference, compact):
            file.write_bytes(source.read_bytes())
            os.utime(file, ns=(old, old))
            run([tool, *args, file])
            assert (file.stat().st_mtime_ns != old) == publish and run([work / 'load', file]).stdout == '17\n'
            file.chmod(0o444)
            if not os.access(file, os.W_OK):
                assert (run([tool, *args, file], ok=False).returncode == 1) == publish
            file.chmod(0o644)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('editor', type=Path, help='executable compact editor')
    parser.add_argument('--nix-scanner', type=Path, help='optional installed libnixstore scanner driver (see README)')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='compact-editor-') as temp:
        work = Path(temp)
        reference = upstream(work)
        libraries(work)
        response_extent(reference, args.editor.resolve(), work)
        identity_publication(reference, args.editor.resolve(), work)
        retired_object(reference, args.editor.resolve(), work)
        dash_filenames(reference, args.editor.resolve(), work)
        no_sort(reference, args.editor.resolve(), work)
        runtime_symbols.check(args.editor.resolve(), work, library, sections, dynamic, run)
        cases = []
        for label, binary in [('upstream', reference), ('compact', args.editor.resolve())]:
            out = work / ('result-' + label)
            out.mkdir()
            cases.append(exercise(binary, work, out))
            executable_output(binary, out)
        assert cases[0] == cases[1], 'observable results differ'
        old_path = os.fsencode(f"{work / 'old'}:{work / 'new'}") + b'\0'
        counts = [(work / f'result-{name}' / 'shrunk').read_bytes().count(old_path)
                  for name in ('upstream', 'compact')]
        assert (work / 'original').read_bytes().count(old_path) == 1 and counts == [0, 0], counts
        for name in ('upstream', 'compact'):
            live = (work / f'result-{name}' / 'kept').read_bytes()
            assert (old_path in dynamic(live)[0]) == (name == 'upstream'), 'shared SONAME suffix'
        print(f"Obsolete complete path copies after shrinking: upstream {counts[0]}, compact {counts[1]}")
        scanner = args.nix_scanner.resolve() if args.nix_scanner else None
        store_hashes(reference, args.editor.resolve(), work, scanner)
        relocated_package.check(reference, args.editor.resolve(), work, library, run, readelf, OLD, NEW, dynamic=dynamic)
        program_headers.check(args.editor.resolve(), work, run, readelf, dynamic, OLD, NEW)
        resolution_note.check(reference, args.editor.resolve(), work, run, sections)
        package_options.check(reference, args.editor.resolve(), work, library, sections, run)
        rename.check(reference, args.editor.resolve(), work, library, sections, run)
        deletion.check(reference, args.editor.resolve(), work, library, run, readelf, dynamic, sections)
        prepend.check(reference, args.editor.resolve(), work, library, run, readelf, dynamic, sections)
        dynamic_objects.check(reference, args.editor.resolve(), work, library, run, sections)
        interpreter.check(reference, args.editor.resolve(), work, run, sections, scanner)
        soname.check(reference, args.editor.resolve(), work, library, run, dynamic, sections)
        page_size.check(reference, args.editor.resolve(), work, run, readelf, dynamic, OLD, NEW)
        foreign_formats.check(reference, args.editor.resolve(), work, run)
        path_consumers.check(reference, args.editor.resolve(), work, run, OLD, library)
        nodeflib_formats.check(reference, args.editor.resolve(), work, run)
        stack.check(reference, args.editor.resolve(), work, run)
        foreign_readers.check(args.editor.resolve(), work)
        i386_paths.check(args.editor.resolve(), work, run)
        armhf_prefix.check(reference, args.editor.resolve(), work, run)
        debug_permissions.check(reference, args.editor.resolve(), work, run)
        startup_words.check(args.editor.resolve(), work, run, sections)
        installed_foreign(reference, args.editor.resolve(), work)
        path_listing(reference, args.editor.resolve(), work)
        named_paths.check(reference, args.editor.resolve(), work, run, library, sections, dynamic)
        needed_listing(reference, args.editor.resolve(), work)
        split_owners(reference, args.editor.resolve(), work)
        versioned_replacement(reference, args.editor.resolve(), work)
        print('Upstream and compact editor agree on ABI, fresh and stored longer names, ordered dependencies,')
        print('byte-valued SET, ordered ADD, provider-sensitive SHRINK, command order, live aliases, duplicate RUNPATHs and native loads.')
        print('Versioned replacement updates both filenames and loads provider 29. Compact retains a live CHECK_1 suffix that upstream overwrites.')
        print('Split-owner boundary: upstream rewrites the linked name and loads the new provider; compact preserves the refused destination.')


if __name__ == '__main__':
    main()
