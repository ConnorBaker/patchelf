"""Move the original empty GNU export prefix to a dedicated bounded LOAD.
The exact original ELF is supplied explicitly; no compiler or linker is used.
"""
import argparse, hashlib, json, pathlib, struct

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--source', type=pathlib.Path, required=True)
p.add_argument('--out', type=pathlib.Path, required=True)
a = p.parse_args()
data = a.source.read_bytes()
assert hashlib.sha256(data).hexdigest() == '1e4aa55f66d8df5e95a192e303f9ece7f045964c91cac6b36e5f775041c3f24b'
a.out.mkdir(parents=True, exist_ok=False)
b = bytearray(data)
phoff, shoff = struct.unpack_from('<QQ', b, 32)
pe, pn, se, sn = struct.unpack_from('<HHHH', b, 54)
programs = [struct.unpack_from('<IIQQQQQQ', b, phoff+i*pe) for i in range(pn)]
sections = [struct.unpack_from('<IIQQQQIIQQ', b, shoff+i*se) for i in range(sn)]
notes = [i for i, row in enumerate(programs) if row[0] == 4]
hashes = [i for i, row in enumerate(sections) if row[1] == 0x6ffffff6]
assert len(notes) == len(hashes) == 1
gi = hashes[0]
g = sections[gi]
assert g[5] == 28
payload = data[g[4]:g[4]+g[5]]
assert struct.unpack('<IIIIQI', payload) == (1, 1, 1, 0, 0, 0)
off, va = 0x12000, 0x32000
assert len(b) <= off
b.extend(bytes(off+28-len(b)))
b[off:off+28] = payload
struct.pack_into('<IIQQQQQQ', b, phoff+notes[0]*pe, 1, 4, off, va, va, 28, 28, 0x10000)
struct.pack_into('<QQ', b, shoff+gi*se+16, va, off)
dynamic = [row for row in programs if row[0] == 2]
assert len(dynamic) == 1
patched = []
for at in range(dynamic[0][2], dynamic[0][2]+dynamic[0][5], 16):
    tag, value = struct.unpack_from('<QQ', b, at)
    if tag == 0x6ffffef5:
        struct.pack_into('<Q', b, at+8, va)
        patched.append(at+8)
assert len(patched) == 1
# Keep source-local section-symbol roots coherent with the moved hash section.
for s in sections:
    if s[1] == 2:
        for at in range(s[4], s[4]+s[5], s[9]):
            if b[at+4] & 15 == 3 and struct.unpack_from('<H', b, at+6)[0] == gi:
                struct.pack_into('<Q', b, at+8, va)
rows = []
cases = [('boundary', b'', 28, 0, 0),
         ('neighbor-zero', bytes(40), 28, 0, 0),
         ('neighbor-marker', b'Z'*40, 28, 0, 0),
         ('wide-marker', b'Z'*40, 68, 0, 0),
         ('nonzero-bucket', bytes(40), 28, 1, 0),
         ('nonzero-bloom', b'', 28, 0, 2**64-1)]
for name, neighbor, width, bucket, bloom in cases:
    target = bytearray(b)
    target.extend(neighbor)
    struct.pack_into('<Q', target, phoff+notes[0]*pe+32, width)
    struct.pack_into('<Q', target, phoff+notes[0]*pe+40, width)
    struct.pack_into('<I', target, off+24, bucket)
    struct.pack_into('<Q', target, off+16, bloom)
    f = a.out / (name+'.elf')
    f.write_bytes(target)
    rows.append(dict(case=name, source_sha256=hashlib.sha256(target).hexdigest(),
                     size=len(target), gnu_offset=off, gnu_address=va,
                     declared_backing=width, table_end=off+28,
                     neighbor=neighbor.hex(), bucket=bucket, bloom=bloom))
(a.out / 'fixtures.json').write_text(json.dumps(rows, indent=2)+'\n')
