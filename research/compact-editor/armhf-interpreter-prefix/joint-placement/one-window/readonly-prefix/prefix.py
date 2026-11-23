"""One ELF32LE ET_EXEC witness. The active ELF readers come from the parent experiment."""
from pathlib import Path
import runpy
import struct

source = runpy.run_path(str(Path(__file__).resolve().parents[1]/'subscriptions.py'))
Elf, interpreter, runpath = (source[k] for k in ('E', 'I', 'P'))


def prefix(raw, keep_sh=False, mirror=True):
    elf = Elf(raw)
    rx_at, rx = elf.program(1)
    assert rx[1] == 0 and rx[2] == rx[3] and rx[4] == rx[5] and rx[6] == 5
    page = rx[7]
    assert page == 4096 and all(page % max(1, p[7]) == 0 for _, p in elf.programs)
    assert all(page % max(1, s[8]) == 0 for _, s in elf.sections)
    interp_at, old = elf.section(b'.interp')
    pool_at, strings = elf.section(b'.dynstr')
    _, dyn = elf.section(b'.dynamic')
    (pool, size), names = elf.strings()
    assert names == [(1, 'libc.so.6')] and (pool, size) == strings[4:6]
    ip = interpreter+b'\0'
    names = raw[pool:pool+size]+runpath+b'\0'
    head = struct.unpack_from('<H', raw, 40)[0]
    phoff, shoff = struct.unpack_from('<II', raw, 28)
    sht = len(elf.sections)*40
    stop = head + len(ip) + len(names)
    if keep_sh:
        assert stop <= shoff
    need = max(stop, shoff+sht if keep_sh else 0)
    delta = (need+page-1)//page*page
    assert delta <= rx[2] and phoff+len(elf.programs)*32 <= rx[4]
    out = bytearray(delta)+bytearray(raw)
    out[:head] = raw[:head]
    for origin in ((0,delta) if mirror else (0,)):
        struct.pack_into('<II', out, origin+28, phoff+delta, shoff if keep_sh else shoff+delta)

    out[head:stop] = ip+names
    va = rx[2]-delta+head
    for at,p in elf.programs:
        b = at+delta
        if at == rx_at:
            struct.pack_into('<4I',out,b+8,p[2]-delta,p[3]-delta,p[4]+delta,p[5]+delta)
        elif p[0] == 3:
            struct.pack_into('<5I',out,b+4,head,va,va,len(ip),len(ip))
        elif p[4] or p[5]:
            struct.pack_into('<I',out,b+4,p[1]+delta)
    # Preserve every old section ordinal, reference and ordinary VA. The two
    # requested string views point to disjoint intervals on the new RX page.
    for at,r in elf.sections:
        if r[1]:
            struct.pack_into('<I', out, at+delta+16, r[4]+delta)
    for at,offset,address,length in [(interp_at,head,va,len(ip)),(pool_at,head+len(ip),va+len(ip),len(names))]:
        struct.pack_into('<3I',out,at+delta+12,address,offset,length)
    out[delta+old[4]:delta+old[4]+old[5]] = bytes(old[5])
    rows = [(29,size)]
    for tag,n in struct.iter_unpack('<II', raw[dyn[4]:dyn[4]+dyn[5]]):
        rows.append((tag, {5:va+len(ip),10:len(names)}.get(tag,n)))
        if tag == 0:
            break
    packed = b''.join(struct.pack('<II',*pair) for pair in rows)
    assert rows[-1][0] == 0 and len(packed) <= dyn[5]
    out[delta+dyn[4]:delta+dyn[4]+len(packed)] = packed
    if keep_sh:
        out[shoff:shoff+sht] = out[delta+shoff:delta+shoff+sht]
    return bytes(out)
