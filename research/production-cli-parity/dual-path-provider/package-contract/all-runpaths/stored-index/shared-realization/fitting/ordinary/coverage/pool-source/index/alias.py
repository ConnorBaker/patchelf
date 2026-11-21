"""Declare the libzstd .comment section over a byte of the DYNAMIC path-value cell."""
import struct
from pathlib import Path

def path_value(source: Path):
    b = bytearray(source.read_bytes())
    if b[:6] != b'\x7fELF\x02\x01':
        raise ValueError('expected ELF64 little-endian')
    off, = struct.unpack_from('<Q', b, 40)
    stride, count, names = struct.unpack_from('<HHH', b, 58)
    rows = [struct.unpack_from('<IIQQQQIIQQ', b, off+i*stride) for i in range(count)]
    base = rows[names][4]
    section, = [i for i, r in enumerate(rows) if b[base+r[0]:].split(b'\0',1)[0] == b'.comment']
    dyn, = [r for r in rows if r[1] == 6]
    field, = [p+8 for p in range(dyn[4], dyn[4]+dyn[5], 16)
              if struct.unpack_from('<Q', b, p)[0] in (15,29)]
    return b, rows, off+stride*section, section, dyn, field

def dangling(source: Path, target: Path):
    b, rows, _, _, dyn, field = path_value(source)
    struct.pack_into('<Q', b, field, rows[dyn[6]][5])
    target.write_bytes(b)

def alias(source: Path, target: Path, lane: int) -> dict:
    if lane not in range(8):
        raise ValueError('expected byte in the path index')
    b, _, header, section, dyn, field = path_value(source)
    addr = dyn[3] + field-dyn[4] + lane
    before = b[field+lane]
    struct.pack_into('<QQQQ', b, header+8, 2, addr, field+lane, 1)
    target.write_bytes(b)
    return dict(section=section, span=field+lane, va=addr, before=before)
