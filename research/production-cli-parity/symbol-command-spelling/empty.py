from pathlib import Path
import json, struct as T, subprocess as U, sys
import argparse
p = argparse.ArgumentParser(description='Check the clear and rename input domains on minimal section tables')
for key in ['baseline', 'candidate', 'upstream', 'work']:
    p.add_argument('--' + key, required=True, type=Path)
a = p.parse_args()
w = a.work.resolve()
w.mkdir()
(w / 'empty-map').write_text('')
(w / 'rename').write_text('keep next\n')

def minimal(pool, idx, empty_versions=False):
    names = b'\x00.shstrtab\x00.dynstr\x00.dynsym\x00.gnu.version\x00'
    shnum = 5
    data = bytearray(64 + 64 * shnum)
    tabs = []

    def add(name, kind, content, link, align, ent, info=0):
        data.extend(b'\x00' * (-len(data) % align))
        start = len(data)
        data.extend(content)
        tabs.append((names.index(name), kind, 0, 0, start, len(content), link, info, align, ent))
    tabs.append((0,) * 10)
    add(b'.shstrtab', 3, names, 0, 1, 0)
    add(b'.dynstr', 3, pool, 0, 1, 0)
    add(b'.dynsym', 11, b''.join((T.pack('<IBBHQQ', i, 0, 0, 0, 0, 0) for i in idx)), 2, 8, 24, len(idx))
    add(b'.gnu.version', 1879048191, b''.join((T.pack('<H', i + 2) for i in range(len(idx)))) if not empty_versions else b'', 3, 2, 2)
    T.pack_into('<16sHHIQQQIHHHHHH', data, 0, b'\x7fELF\x02\x01\x01' + bytes(9), 3, 183, 1, 0, 0, 64, 0, 64, 56, 0, 64, 5, 1)
    for i, t in enumerate(tabs):
        T.pack_into('<II4QII2Q', data, 64 + 64 * i, *t)
    return data
r = {}
for key, pool, idx in [('empty-pool-no-rows', b'', []), ('empty-pool-unnamed', b'', [0]), ('one-null-no-rows', b'\x00', []), ('one-null-unnamed', b'\x00', [0]), ('zero-positive', b'\x00gap\x00', [0, 4]), ('bad-first', b'X\x00', [0])]:
    f = w / (key + '.elf')
    f.write_bytes(minimal(pool, idx))
    r[key] = {}
    for op, arg in [('--clear-symbol-version', ''), ('--clear-symbol-version', 'X'), ('--rename-dynamic-symbols', 'empty-map'), ('--rename-dynamic-symbols', 'rename')]:
        k = op + '/' + arg
        r[key][k] = {}
        for label, cmd in [('baseline', a.baseline), ('candidate', a.candidate), ('upstream', a.upstream)]:
            out = w / 'section-out'
            out.write_bytes(b'sentinel')
            z = U.run([cmd, op, arg, '--output', out, f], cwd=w, capture_output=True)
            r[key][k][label] = [z.returncode, z.stderr.decode().strip(), out.read_bytes() == b'sentinel']
print(json.dumps(r, indent=2))
