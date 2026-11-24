"""Version, relocation and fixed-ordinal consumers on GNU ELF64 little-endian sources."""
from collections import Counter
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parents[2] / 'editor/tests'))
from comparison import library, sections, upstream


def hash32(name):
    result = 5381
    for byte in name:
        result = (33 * result + byte) & 0xffffffff
    return result


def one_bucket(src, dst, rename=None):
    data = bytearray(src.read_bytes())
    shoff, width, rows = sections(data)
    si, syms = next((i, r) for i, r in enumerate(rows) if r[1] == 11)
    hi, table = next((i, r) for i, r in enumerate(rows) if r[1] == 0x6ffffff6 and r[6] == si)
    pool = rows[syms[6]][4]
    records = range(syms[4], syms[4] + syms[5], syms[9])
    word = lambda off: struct.unpack_from('<I', data, off)[0]
    slots = [pool + word(off) for off in records]
    names = [bytes(data[p:data.index(0, p)]) for p in slots]
    buckets, first, blooms, shift = struct.unpack_from('<4I', data, table[4])
    counts = Counter(names)
    query = next(i for i in reversed(range(first, len(names))) if names[i] and counts[names[i]] == 1
                 and not data[records[i] + 5] & 3 and data[records[i] + 4] >> 4 == 1)
    start = word(table[4] + 16 + 8 * blooms + 4 * (hash32(names[query]) % buckets))
    old_names = list(names)
    if rename:
        for i, name in enumerate(old_names):
            if name != b'vapi':
                continue
            if rename in old_names:
                struct.pack_into('<I', data, records[i], slots[old_names.index(rename)] - pool)
            else:
                assert len(rename) == len(name)
                data[slots[i]:slots[i] + len(name)] = rename
            names[i] = rename
    hashes = [hash32(n) for n in names[first:]]
    bits = [0] * blooms
    for h in hashes:
        bits[(h // 64) % blooms] |= (1 << (h % 64)) | (1 << ((h >> shift) % 64))
    chains = [(h & ~1) | (i + 1 == len(hashes)) for i, h in enumerate(hashes)]
    wire = struct.pack(f'<4I{blooms}QI{len(chains)}I', 1, first, blooms, shift, *bits, first, *chains)
    assert first > 0 and hashes and len(wire) <= table[5]
    struct.pack_into('<Q', data, shoff + hi * width + 32, len(wire))
    data[table[4]:table[4]+len(wire)] = wire
    original = src.read_bytes()
    retained = {4, 0x6fffffff}  # SHT_RELA and SHT_GNU_versym
    if rename == b'zzzz':
        retained.add(11)
    for row in rows:
        if row[1] in retained:
            window = slice(row[4], row[4] + row[5])
            assert data[window] == original[window]
    dst.write_bytes(data)
    return old_names, query, buckets, query - start + 1, query - first + 1


def run(d, reference):
    source = d / 'lib.so'
    script = d / 'versions'
    script.write_text('V1 { global: vapi; }; V2 { global: vapi; stored; padding_export_*; local: *; } V1;')
    body = """int older(void){return 11;} int latest(void){return 22;}
__asm__(".symver older,vapi@V1"); __asm__(".symver latest,vapi@@V2");
extern int vapi(void); int (*stored)(void) = vapi;
""" + ''.join(f'int padding_export_{i}(void){{return {i};}}\n' for i in range(10, 40))
    library(source, body, '-Wl,--hash-style=gnu,--version-script=' + str(script))
    probe = d / 'lookup'
    subprocess.run(['cc', '-Wall', '-Werror', HERE / 'lookup.c', '-ldl', '-o', probe], check=True)
    for new in [b'zzzz', b'padding_export_10']:
        one, cpp, remap = d / 'one.so', d / 'upstream.so', d / 'map'
        old_names, *_ = one_bucket(source, one, new)
        original_index = str(old_names.index(b'vapi'))
        remap.write_bytes(b'vapi ' + new + b'\n')
        subprocess.run([reference, '--rename-dynamic-symbols', remap, '--output', cpp, source], check=True)
        def call(f, name, missing):
            return subprocess.check_output([probe, f, name, original_index, missing], text=True).split()
        baseline, stable, upstream_answers = call(source,b'vapi',b'zzzz'), call(one,new,b'vapi'), call(cpp,new,b'vapi')
        assert baseline == ['22','11','22','22','vapi']
        if new == b'zzzz':
            assert stable[:4] == upstream_answers[:4] == baseline[:4]
            assert stable[4] == 'zzzz' and upstream_answers[4] != 'zzzz'
        else:
            assert stable[:4] == ['-1','11','10','10'] and upstream_answers[:4] == ['-1','11','22','22']
        print(new.decode(), original_index, baseline, stable, upstream_answers)
    src = Path(subprocess.check_output(['c++','-print-file-name=libstdc++.so'],text=True).strip()).resolve()
    one = d / 'large.so'
    names, i, nb, old, new = one_bucket(src,one)
    for f in (src,one):
        assert subprocess.check_output([probe,f,names[i],str(i)]).strip() == names[i] + b' 1'
    print(src.name, names[i], 'index',i,'buckets',nb,'chain visits',old,new)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        run(work, Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else upstream(work))
