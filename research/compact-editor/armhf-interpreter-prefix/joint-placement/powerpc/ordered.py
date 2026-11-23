"""Ordered RELA discriminator for the recorded ELF32 big-endian GNU executable."""

import struct
from hashlib import sha256


def ordered_cases(original, libc):
    """Return a private provider and two executables differing at the first r_offset."""
    assert sha256(original).hexdigest() == 'c4ae586ca7affad8a6d665c6d9f12964f0e72276955ba76759193e3a8531d5a2'
    assert sha256(libc).hexdigest() == 'c0e1db47addb1f3981160672384d4f4f0f18a9d3c8a37db0fe06682288b4742d'
    provider = bytearray(libc)
    # puts@@GLIBC_2.0, DYNSYM #267, resolves to the old PT_PHDR.p_flags.
    record = 0x5934 + 267 * 16
    assert struct.unpack_from('>I', provider, record + 4)[0] == 0x851d0
    struct.pack_into('>I', provider, record + 4, 0x1000004c)
    struct.pack_into('>H', provider, record + 14, 0xfff1)
    assert sha256(provider).hexdigest() == '6b7fccc4b6e4177ddeea8c16643b63a044b61b6e695bbae4513a21d3162891f7'

    source = bytearray(original)
    put = lambda off, *words: struct.pack_into('>' + 'I' * len(words), source, off, *words)
    put(52 + 2 * 32 + 24, 7)  # RWX header LOAD backs both the old PHT and RELA.
    for pos in range(0x71c, 0x7f4, 8):
        tag, = struct.unpack_from('>I', source, pos)
        if tag == 7:
            put(pos + 4, 0x10000500)
        if tag == 8:
            put(pos + 4, 24)
    sht, = struct.unpack_from('>I', source, 32)
    for row in range(sht, sht + 40 * 40, 40):
        kind, _, _, off = struct.unpack_from('>4I', source, row + 4)
        if kind == 4 and off == 0x294:
            put(row + 12, 0x10000500, 0x500, 24)
    # GLOB_DAT puts writes R1.r_offset, then GLOB_DAT weak __gmon_start__ writes zero.
    put(0x500, 0x1000050c, 0x114, 0, 0x10010810, 0x214, 0)
    # Entry receives auxv in r6. Return the first active AT_PHDR p_flags.
    code = bytes.fromhex('38860000 80a40000 80c40004 38840008 2c050003 4082fff0 80660018 38000001 44000002')
    source[0x33c:0x33c + len(code)] = code
    redirected = bytes(source)
    put(0x500, 0x10010814)  # Retarget R0 to an ordinary data word.
    control = bytes(source)
    assert sha256(redirected).hexdigest() == '7304ba376d5183cd3377281e73e5cfa8ad78595a784a9b49c409c64c6efbe50e'
    assert sha256(control).hexdigest() == '873fb88c97cfe39d569e370903a21a8ed4df7883c1e48e2ecf7183dfc8f67859'
    return bytes(provider), redirected, control
