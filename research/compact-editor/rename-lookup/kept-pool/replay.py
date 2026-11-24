"""Compare exported old-pool and active symbol-ordinal readings on GNU ELF64LE."""
import ctypes
import os
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
tests = here.parents[3] / 'editor/tests'
sys.path.insert(0, str(tests))
from comparison import library, sections
from rename import fixture, symbol_names

cpp, prior, chosen, *forward = map(lambda name: Path(name).resolve(), sys.argv[1:])
target = 'new_versioned_provider'
flags = ['--no-clobber-old-sections', '--rename-dynamic-symbols']

def execute(*args, check=True, **kwargs):
    return subprocess.run(args, capture_output=True, check=check, **kwargs)

def owner_rows(src):
    _, _, rows = sections(src.read_bytes())
    syms = next(s for s in rows if s[1] == 11)
    return rows, syms

def old_pool(src, out):
    rows, syms = owner_rows(src)
    pos, size = rows[syms[6]][4:6]
    assert out.read_bytes()[pos:pos + size] == src.read_bytes()[pos:pos + size]
    newrows, newsyms = owner_rows(out)
    return pos, newrows[newsyms[6]][4], size

def ordinal_rows(path):
    b = path.read_bytes()
    rows, sym = owner_rows(path)
    vers = next(s[4] for s in rows if s[1] == 0x6fffffff)
    symbols = []
    for i, name in enumerate(symbol_names(path,sections)):
        _, info, visibility, _, value, size = struct.unpack_from('<IBBHQQ',b,sym[4]+i*sym[9])
        version, = struct.unpack_from('<H',b,vers+2*i)
        symbols.append((target if name == 'vapi' else name, info, visibility, value, size, version))
    rels = [(offset, info & 0xffffffff, addend, info >> 32) for s in rows if s[1] == 4 and s[6] == rows.index(sym)
            for offset, info, addend in struct.iter_unpack('<QQq',b[s[4]:s[4]+s[5]])]
    return symbols, rels

def ordinal(style, d):
    src = d / (style + '.so')
    fixture(src, style, library)
    old = str(symbol_names(src, sections).index('vapi'))
    mapping = d / 'map'
    mapping.write_text(f'vapi {target}\n')

    def inspect(src, name, absent):
        observer = execute(d/'lookup', src, name, old, absent, env={**os.environ, 'LD_AUDIT': str(d/'audit.so')})
        values = observer.stdout.decode().split()
        assert values[:4] == ['22','11','22','22']
        seen = [int(line.split()[2]) for line in observer.stderr.splitlines() if line.startswith(b'audit ')]
        assert len(seen) == 3
        return seen, values[4]

    for key, hit in [('vapi', True), ('unused_map_entry', False)]:
        original = src.read_bytes()
        timestamp = 1_230_000_000_000_000_000
        os.utime(src, ns=(timestamp, timestamp))
        mapping.write_text(f'{key} {key}\n')
        result = execute(chosen, *flags, mapping, src)
        assert not result.stdout and src.read_bytes() == original
        assert (src.stat().st_mtime_ns != timestamp) == hit
    mapping.write_text(f'vapi {target}\n')
    initial = inspect(src, 'vapi', target)
    assert initial[1] == 'vapi'
    for label, tool in [('cpp', cpp), ('prior', prior), ('chosen', chosen)]:
        out = d/(style + '.' + label)
        out.write_bytes(b'prior target')
        change = execute(tool, '--add-debug-tag', *flags, mapping, '--output', out, src, check=False)
        if label == 'prior':
            assert change.returncode and out.read_bytes() == b'prior target'
            continue
        assert change.returncode == 0, change.stderr
        actual = inspect(out, target, 'vapi')
        old_pool(src, out)
        before, refs = ordinal_rows(src)
        after, new_refs = ordinal_rows(out)
        assert len(set(after)) == len(before) == len(after)
        permutation = [after.index(row) for row in before]
        assert sorted(permutation) == list(range(len(before)))
        assert [(off,typ,add,permutation[sym]) for off,typ,add,sym in refs] == new_refs
        assert actual[0] == [permutation[i] for i in initial[0]]
        print(style,label,'relocation symbol ordinals',[(i[3],j[3]) for i,j in zip(refs,new_refs)])
        if label == 'chosen' or style == 'sysv':
            assert actual == (initial[0], target)
        print(style, label, 'caller ordinals', initial, actual)

def subscriber(style, d):
    src = d/(style+'.reader.so')
    c = d/'reader.c'
    c.write_text('int old_api(void){return 73;} unsigned char watched=121;\n')
    execute('cc', '-O1', '-nostdlib', '-fPIC', '-shared', '-Wl,-z,separate-code',
            '-Wl,--hash-style=' + style, c, '-o', src)
    rows, syms = owner_rows(src)
    dyn = next(s for s in rows if s[1] == 6)
    where = next(p+8 for p in range(dyn[4], dyn[4]+dyn[5], 16)
                 if int.from_bytes(src.read_bytes()[p:p+8], 'little') == 5)
    body = bytearray(src.read_bytes())
    i = symbol_names(src, sections).index('watched')
    struct.pack_into('<HQ', body, syms[4]+24*i+6, rows.index(dyn), dyn[3]+where-dyn[4])
    src.write_bytes(body)

    def read(file, name):
        lib = ctypes.CDLL(str(file))
        assert getattr(lib, name)() == 73
        return ctypes.c_ubyte.in_dll(lib, 'watched').value

    original = read(src, 'old_api')
    name = 'long_new_packaging_api_name'
    mapping = d/'map'
    mapping.write_text(f'old_api {name}\n')
    for label, tool in [('cpp',cpp),('prior',prior),('chosen',chosen),*zip(['force-move'],forward)]:
        out = d/(style+'-'+label+'.watched')
        out.write_bytes(b'untouched')
        attempt = execute(tool,*flags,mapping,'--output',out,src,check=False)
        if label in ('prior','force-move'):
            assert attempt.returncode and out.read_bytes() == b'untouched'
            continue
        assert attempt.returncode == 0, attempt.stderr
        layout, value = old_pool(src,out), read(out,name)
        if label == 'chosen':
            assert value == original
        print(style, label, 'pool (old, new, size), watched', layout, original, value)

with TemporaryDirectory(prefix='symbol-readers-') as temp:
    work = Path(temp)
    execute('cc','-Wall','-Werror',tests/'rename_lookup.c','-ldl','-o',work/'lookup')
    execute('cc','-Wall','-Werror','-shared','-fPIC',here/'ordinal.c','-o',work/'audit.so')
    for format in ('gnu','sysv','both'):
        ordinal(format, work)
        subscriber(format, work)
