"""ELF64-LE finite comparison; static glibc-2.39 load-command model, no execution.
Usage: python3 check.py SOURCE OUTPUT... > report.json
Mappings use rounded LOAD spans in order, private-map writes, exact BSS zeroing,
and RELRO rounding from pinned dl-load.c/dl-map-segments.h/dl-reloc.c.
EOF padding is zero ONLY inside the last file page; later pages raise an error.
"""
import argparse
import hashlib
import json
import struct
import sys
from pathlib import Path

def align(n, p):
    return (n + p - 1) // p * p

def selected_phdr(commands, phoff, phnum):
    """glibc l_phdr is a zero sentinel: a zero candidate does not stop scanning."""
    selected = 0
    for start, end, fileoff, flags, dataend, allocend in commands:
        if selected == 0 and fileoff <= phoff and (phoff + phnum * 56 <= end - start + fileoff):
            selected = start + phoff - fileoff
    return selected or None

class ELF:

    def __init__(self, path):
        self.path = str(path)
        self.b = Path(path).read_bytes()
        b = self.b
        assert b[:6] == b'\x7fELF\x02\x01', 'requires ELF64 little endian'
        self.po, self.so = struct.unpack_from('<QQ', b, 32)
        assert len(b) >= 64, 'ELF header truncated'
        self.pw, self.pn, self.sw, self.sn = struct.unpack_from('<4H', b, 54)
        assert (self.pw, self.sw) == (56, 64)
        assert self.po + self.pn * 56 <= len(b), 'PHT truncated'
        assert self.so + self.sn * 64 <= len(b), 'SHT truncated'
        self.ph = [struct.unpack_from('<II6Q', b, self.po + 56 * k) for k in range(self.pn)]
        self.sh = [struct.unpack_from('<II4QII2Q', b, self.so + 64 * k) for k in range(self.sn)]
        assert all((row[0] != 6 for row in self.ph)), 'bounded profile excludes PT_PHDR'
        for row in self.ph:
            assert row[2] + row[5] <= len(b), 'program file payload truncated'
        for row in self.sh:
            if row[1] != 8:
                assert row[4] + row[5] <= len(b), 'section file payload truncated'
        self.loads = [r for r in self.ph if r[0] == 1]
        self.rw, = [r for r in self.loads if r[1] == 6]
        self.dy, = [r for r in self.ph if r[0] == 2]
        self.rows = []
        for at in range(self.dy[2], self.dy[2] + self.dy[5], 16):
            row = struct.unpack_from('<QQ', b, at)
            self.rows.append(row)
            if row[0] == 0:
                break
        assert self.rows[-1][0] == 0

    def fingerprint(self):
        return dict(path=self.path, bytes=len(self.b), sha256=hashlib.sha256(self.b).hexdigest())

    def commands(self, p):
        return [(r[3] // p * p, align(r[3] + r[5], p), r[2] // p * p, r[1], r[3] + r[5], r[3] + r[6]) for r in self.loads]

    def memory(self, v, p, zero=True):
        hits = [c for c in self.commands(p) if c[0] <= v < c[1]]
        if not hits:
            return None
        s, e, f, flags, de, ae = hits[-1]
        off = f + v - s
        if zero and de <= v < ae:
            return 0
        if off >= align(len(self.b), p):
            raise ValueError('whole mapped file page beyond EOF')
        return self.b[off] if off < len(self.b) else 0

    def phdr(self, p):
        return selected_phdr(self.commands(p), self.po, self.pn)

    def permissions(self, v, p, sealed):
        hits = [c[3] for c in self.commands(p) if c[0] <= v < c[1]]
        if not hits:
            return None
        if sealed and any((r[3] // p * p <= v < (r[3] + r[6]) // p * p for r in self.ph if r[0] == 1685382482)):
            return 4
        return hits[-1]

def compare(src, t, retain_nobits_offset=False):
    checks = {}
    add = lambda name, value: checks.update({name: bool(value)})
    add('header_except_policy_offsets', src.b[:32] == t.b[:32] and src.b[32:64] == t.b[32:64])
    add('same_program_and_section_counts', (src.pn, src.sn) == (t.pn, t.sn))
    add('programs_equal_except_file_offsets', all((a[:2] + a[3:] == b[:2] + b[3:] for a, b in zip(src.ph, t.ph))))
    add('dynamic_ordered_remove_all_paths', t.rows == [r for r in src.rows if r[0] not in (15, 29)])
    add('selected_dynamic_physical_virtual_agree', t.dy[2] - t.rw[2] == t.dy[3] - t.rw[3])
    sink = t.rw[2]
    base = src.rw[2]
    width = src.rw[5]
    add('source_append_bounds', len(src.b) <= sink and sink + width == len(t.b))
    add('full_RW_offset_congruence', sink % src.rw[7] == t.rw[3] % src.rw[7])
    allowed = set()
    for k, (a, b) in enumerate(zip(src.ph, t.ph)):
        if a[2] != b[2]:
            add('program_%d_offset_referent' % k, base <= a[2] and a[2] + a[5] <= base + width and (a[2] - base == a[3] - src.rw[3]) and (b[2] == sink + a[2] - base))
            allowed.update(range(src.po + k * 56 + 8, src.po + k * 56 + 16))
    changed = []
    nobits = []
    for k, (a, b) in enumerate(zip(src.sh, t.sh)):
        add('section_%d_nonoffset_fields' % k, a[:4] + a[5:] == b[:4] + b[5:])
        if a[1] == 8:
            nobits.append(dict(index=k, source_offset=a[4], target_offset=b[4], size=a[5]))
            if retain_nobits_offset:
                add('nobits_%d_retained_offset_and_size' % k, a[4] == b[4] and a[5] == b[5])
        elif a[1] != 6:
            add('section_%d_initializer' % k, src.b[a[4]:a[4] + a[5]] == t.b[b[4]:b[4] + b[5]])
        if a[4] != b[4]:
            changed.append(k)
            if a[1] != 8:
                add('section_%d_offset_referent' % k, bool(a[2] & 2) and base <= a[4] and (a[4] + a[5] <= base + width) and (a[4] - base == a[3] - src.rw[3]) and (b[4] == sink + a[4] - base))
            allowed.update(range(src.so + k * 64 + 24, src.so + k * 64 + 32))
    add('source_prefix_frame', all((a == b or k in allowed for k, (a, b) in enumerate(zip(src.b, t.b)))))
    add('append_gap_zero', not any(t.b[len(src.b):sink]))
    add('RX_64KiB_file_page_equal', src.b[:65536] == t.b[:65536])
    pages = {}
    for p in (4096, 16384, 65536):
        ph = t.phdr(p)
        srcph = src.phdr(p)
        pht = bytes((t.memory(ph + j, p) for j in range(t.pn * 56))) if ph is not None else b''
        add('actual_PHT_contents_%d' % p, pht == t.b[t.po:t.po + t.pn * 56])
        r, = [r for r in src.loads if r[1] == 4]
        start = r[3] + r[5]
        end = align(start, p)
        taildiff = sum((src.memory(v, p) != t.memory(v, p) for v in range(start, end)))
        z0 = t.rw[3] + t.rw[5]
        z1 = t.rw[3] + t.rw[6]
        add('BSS_after_zero_%d' % p, all((t.memory(v, p) == 0 for v in range(z0, z1))))
        pages[str(p)] = dict(load_commands=t.commands(p), source_phdr=srcph, target_phdr=ph, phdr_flags_before=t.permissions(ph, p, False), phdr_flags_after_RELRO=t.permissions(ph, p, True), R_padding_changed_bytes=taildiff, R_alias_at_258048=t.memory(258048, p), source_BSS_before=[src.memory(v, p, False) for v in range(z0, z1)], target_BSS_before=[t.memory(v, p, False) for v in range(z0, z1)], BSS_after=[t.memory(v, p) for v in range(z0, z1)])
    return dict(input=t.fingerprint(), checks=checks, failed=[k for k, v in checks.items() if not v], changed_section_offsets=changed, nobits=nobits, pages=pages)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--retain-nobits-offset', action='store_true', help='elect retention of source NOBITS offset and size')
    parser.add_argument('source')
    parser.add_argument('outputs', nargs='+')
    args = parser.parse_args()
    src = ELF(args.source)
    out = [compare(src, ELF(path), args.retain_nobits_offset) for path in args.outputs]
    print(json.dumps(dict(source=src.fingerprint(), outputs=out, profile='ELF64 little endian, no PT_PHDR; source/target payloads bounded', retained_NOBITS_offset_policy=args.retain_nobits_offset, scope='Static private LOAD mapping, post-BSS and RELRO phases. No loader execution/equivalence claim; padding differences reported, not silently rejected.'), indent=2))
    return int(any((o['failed'] for o in out)))
if __name__ == '__main__':
    sys.exit(main())
