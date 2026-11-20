import os, sys, subprocess as U, struct as T, json, pathlib as P, hashlib as H
import argparse
p = argparse.ArgumentParser(description='Run the two symbol commands and the native versioned package consumer')
for k in ['baseline', 'candidate', 'upstream', 'work']:
    p.add_argument('--' + k, required=True, type=P.Path)
a = p.parse_args()
w = a.work.resolve()
w.mkdir()
here = P.Path(__file__).resolve().parent
cc = os.environ.get('CC', 'cc')
U.run([cc, '-shared', '-fPIC', '-nostdlib', '-Wl,--hash-style=both', '-Wl,--version-script,' + str(here / 'version.map'), '-o', w / 'lib.so', here / 'lib.c'], check=True)
U.run([cc, here / 'client.c', '-ldl', '-o', w / 'client'], check=True)
tools = [('baseline', a.baseline), ('candidate', a.candidate), ('upstream', a.upstream)]

def sections(b):
    off = T.unpack_from('<Q', b, 40)[0]
    es, count, ns = T.unpack_from('<HHH', b, 58)
    sh = [T.unpack_from('<II4QII2Q', b, off + i * es) for i in range(count)]
    names = sh[ns]
    return {b[names[4] + x[0]:].split(b'\x00', 1)[0].decode(): (off + j * es, x) for j, x in enumerate(sh)}

def view(data):
    ss = sections(data)
    sym = ss['.dynsym'][1]
    st = ss['.dynstr'][1]
    vs = ss['.gnu.version'][1]
    res = {}
    for i in range(sym[5] // 24):
        row = T.unpack_from('<IBBHQQ', data, sym[4] + i * 24)
        res[i] = {'offset': row[0], 'bytes': data[st[4] + row[0]:st[4] + st[5]].split(b'\x00', 1)[0].hex(), 'version': T.unpack_from('<H', data, vs[4] + i * 2)[0]}
    return res
b = bytearray((w / 'lib.so').read_bytes())
ss = sections(b)
st = ss['.dynstr'][1]
sym = ss['.dynsym'][1]
vs = ss['.gnu.version'][1]
initial = view(b)
pos = next((i for i in range(1, st[5]) if b[st[4] + i] == 0))
for i, v in initial.items():
    name = bytes.fromhex(v['bytes'])
    if name in [b'absent', b'empty']:
        T.pack_into('<I', b, sym[4] + i * 24, 0 if name == b'absent' else pos)
base = bytes(b)
(w / 'normal.so').write_bytes(b)
for case in ['zero-pool-nonzero-names', 'zero-pool-all-zero']:
    d = bytearray(b)
    if case.endswith('all-zero'):
        for i in initial:
            T.pack_into('<I', d, sym[4] + i * 24, 0)
    T.pack_into('<Q', d, ss['.dynstr'][0] + 32, 0)
    (w / (case + '.so')).write_bytes(d)
(w / 'blank').write_text('  \n')
(w / 'empty-map').write_text('')
(w / 'nonempty-map').write_text('unmatched new\n')
(w / 'quotes').write_text('"" replacement\n')
(w / 'rename').write_text('keep next\n')
(w / 'empty-response').write_bytes(b'')
r = {}
for source in ['normal', 'zero-pool-nonzero-names', 'zero-pool-all-zero']:
    inp = w / (source + '.so')
    base = inp.read_bytes()
    for label, args in [('clear-empty', ['--clear-symbol-version', '']), ('clear-via-file', ['--clear-symbol-version', '@empty-response']), ('clear-absent', ['--clear-symbol-version', 'absent']), ('clear-keep', ['--clear-symbol-version', 'keep']), ('empty-map', ['--rename-dynamic-symbols', 'empty-map']), ('empty-line', ['--rename-dynamic-symbols', 'blank']), ('quotes', ['--rename-dynamic-symbols', 'quotes']), ('rename-nonmatch', ['--rename-dynamic-symbols', 'nonempty-map']), ('rename-keep', ['--rename-dynamic-symbols', 'rename'])]:
        obs = {}
        for name, exe in tools:
            out = w / ('out-' + source + '-' + label + '-' + name)
            out.write_bytes(b'sentinel')
            proc = U.run([exe, *args, '--output', out, inp], cwd=w, capture_output=True)
            after = out.read_bytes()
            rr = {'status': proc.returncode, 'err': proc.stderr.decode(errors='replace'), 'unchanged_source': base == inp.read_bytes(), 'dest_unchanged': after == b'sentinel'}
            if proc.returncode == 0:
                rows = view(after)
                rr.update(rows=rows)
                if source == 'normal':
                    proc = U.run([w / 'client', out], capture_output=True)
                    rr['guest'] = [proc.returncode, proc.stdout.decode().strip()]
            obs[name] = rr
        r[source + '/' + label] = obs
print(json.dumps({'tools': {k: H.sha256(p.read_bytes()).hexdigest() for k, p in tools}, 'source': view((w / 'normal.so').read_bytes()), 'cases': r}, indent=2))
