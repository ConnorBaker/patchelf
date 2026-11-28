"""Reindex dynsym, dynamic and GNU version-name words on the two pinned ELFs."""
import struct
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[4] / 'editor/tests'))
from comparison import sections

def u(data, at):
    return struct.unpack_from('<I', data, at)[0]

def roles(raw):
    _, _, rows = sections(raw)
    dynamic, = (s for s in rows if s[1] == 6)
    strings = rows[dynamic[6]]
    dynsym, = (s for s in rows if s[1] == 11)
    assert dynsym[6] == dynamic[6]
    pool = raw[strings[4]:strings[4]+strings[5]]
    refs = {}
    for pos in range(dynsym[4], dynsym[4]+dynsym[5], dynsym[9]):
        refs[pos] = ('symbol', 4)
    for pos in range(dynamic[4], dynamic[4]+dynamic[5], dynamic[9]):
        tag, val = struct.unpack_from('<QQ', raw, pos)
        if tag == 0:
            break
        if tag in (1, 14, 15, 29):
            refs[pos+8] = ('dynamic', 8)
    for s in rows:
        if s[1] == 0x6ffffffe:
            assert s[6] == dynamic[6] and s[7] == 1
            pos = s[4]
            assert u(raw,pos+12) == 0
            refs[pos+4] = ('version', 4)
            aux = pos+u(raw,pos+8)
            for _ in range(struct.unpack_from('<H', raw, pos+2)[0]):
                refs[aux+8] = ('version', 4)
                aux += u(raw,aux+12)
        assert s[1] != 0x6ffffffd
    return refs, pool, strings[4]

def prepare(src, mapping, work, pin_f1=False):
    raw = src.read_bytes()
    refs, pool, old = roles(raw)
    names = {}
    for pos, (role, width) in refs.items():
        i = int.from_bytes(raw[pos:pos+width], 'little')
        name = pool[i:pool.index(0,i)]
        names[pos] = mapping.get(name,name) if role == 'symbol' else name
    rev = sorted({s[::-1] for s in names.values() if s})
    words = [s[::-1] for j,s in enumerate(rev) if j+1 == len(rev) or not rev[j+1].startswith(s)]
    if pin_f1:
        prefix = list(pool[1:pool.index(b'f1\0')].split(b'\0')[:-1]) + [mapping[b'f1']]
        assert all(word in words for word in prefix)
        words = prefix + [word for word in words if word not in prefix]
    packed = b'\0'+b''.join(s+b'\0' for s in words)
    out = bytearray(raw)
    for pos, (role, width) in refs.items():
        i = packed.index(names[pos]+b'\0') if names[pos] else 0
        out[pos:pos+width] = i.to_bytes(width,'little')
        if role != 'symbol':
            print(role, names[pos], u(raw,pos), '->', i)
    work.mkdir()
    (work/'table').write_bytes(packed)
    (work/'indices').write_bytes(out)
    print(src, old,len(pool),'->',len(packed))

if __name__ == '__main__':
    name, rules, work = map(Path, sys.argv[1:4])
    prepare(name, dict(l.split() for l in rules.read_bytes().splitlines()), work, sys.argv[4:] == ['--hold-f1'])
