"""Construct small runnable one-dependency packages with varied raw paths and section owners."""
from pathlib import Path
import os
import shutil
import struct
import subprocess as sp
import sys
d, r, tool, reference = map(Path, sys.argv[1:])
sys.path.insert(0, str(r / 'editor/tests'))
from comparison import sections, dynamic
from named_paths import independent_pool
store = d / 'provider'
store.mkdir(exist_ok=True)
sp.run(['cc', '-fPIC', '-shared', '-nostdlib', '-Wl,-soname,libfit.so', '-x', 'c', '-', '-o', store / 'libfit.so'], input=b'int fit(void){return 31;}', check=True)

def path(x):
    return os.fsencode(x)

def link(src, old):
    sp.run(['cc', '-fPIC', '-shared', '-nostdlib', b'-Wl,--build-id=none,-rpath,' + old, '-x', 'c', '-', '-x', 'none', '-L' + str(store), '-lfit', '-o', src], input=b'extern int fit(void); int bound(void){return fit();}', check=True)

def run(f):
    return sp.check_output([sys.executable, '-c', 'import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).bound())', f])

def trial(n, src, case):
    f = d / f'{n}.elf'
    o = d / f'{n}.out'
    f.write_bytes(src)
    printed = sp.run([tool, '--print-rpath', f], capture_output=True, check=True).stdout.rstrip(b'\n')
    assert run(f) == b'31\n'
    shutil.copyfile(f, o)
    p = sp.run([tool, '--shrink-rpath', o], capture_output=True)
    assert run(o) == b'31\n'
    if case == 'refuse':
        assert p.returncode == 1 and p.stderr == b'patchelf: named path owners differ\n' and o.read_bytes() == src
        other = d / f'{n}.upstream'
        shutil.copyfile(f, other)
        sp.run([reference, '--shrink-rpath', other], check=True)
        after = sp.check_output([reference, '--print-rpath', other]).rstrip(b'\n')
        assert run(other) == b'31\n'
        assert (other.read_bytes() == src) == (n == 'split-diff')
        assert after == (os.fsencode(store) if n.endswith('-same') else printed)
    else:
        assert p.returncode == 0 and (o.read_bytes() == src) == (case == 'keep')
    print(n, 'printed=' + repr(printed), 'rc', p.returncode, 'same', o.read_bytes() == src, repr(p.stderr))
    return [n, str(f), str(o), str(p.returncode), case]
lines = []
base = d / 'base'
old = path(d / 'absent') + b':' + path(store)
link(base, old)
v = base.read_bytes()
pool, _, _ = dynamic(v)
lines.append(trial('ordinary', v, 'change'))
for name, raw in [('split-same', pool), ('split-diff', pool.replace(old, b'Q' + old[1:]))]:
    lines.append(trial(name, independent_pool(v, raw, sections), 'refuse'))

def independent_dynamic(v, change):
    shoff, stride, ss = sections(v)
    sh = struct.unpack_from('<H', v, 62)[0]
    i, = [i for i, s in enumerate(ss) if s[1] == 6]
    ds = ss[i]
    orig = ss[sh]
    raw = bytearray(v[ds[4]:ds[4] + ds[5]])
    if change:
        at = next((i for i in range(0, len(raw), 16) if struct.unpack_from('<Q', raw, i)[0] == 29))
        index, = struct.unpack_from('<Q', raw, at + 8)
        struct.pack_into('<QQ', raw, at, 15, index + 1)
    table = bytearray(v[shoff:shoff + len(ss) * stride])
    text = v[orig[4]:orig[4] + orig[5]]
    data = bytearray(v)
    struct.pack_into('<I', table, i * stride, len(text))
    text += b'runtime-dynamic\x00'
    struct.pack_into('<QQ', table, sh * stride + 24, len(data), len(text))
    data += text
    data += bytes(-len(data) % 8)
    new = list(ds)
    new[1:5] = (1, 0, 0, len(data))
    data += raw
    table += struct.pack('<II4QII2Q', *new)
    struct.pack_into('<Q', data, 40, len(data))
    struct.pack_into('<H', data, 60, len(ss) + 1)
    return data + table
for n, change in [('split-dynamic-same', False), ('split-dynamic-role', True)]:
    lines.append(trial(n, independent_dynamic(v, change), 'refuse'))
for name, p in [('raw-target', path(d / 'absent') + b':' + path(store) + b':relative\xff'), ('raw-old', path(d) + b'/dead-\xff:' + path(store)), ('duplicate-dir', path(d / 'absent') + b':' + path(d / 'absent') + b':' + path(store)), ('raw-keep', path(store) + b':relative\xff')]:
    link(base, p)
    lines.append(trial(name, base.read_bytes(), 'keep' if name == 'raw-keep' else 'change'))
link(base, old)
sp.run([tool, '--add-needed', 'libfit.so', base], check=True)
lines.append(trial('duplicate-dep', base.read_bytes(), 'change'))
(d / 'extra.tsv').write_text(''.join(('\t'.join(row) + '\n' for row in lines)))
