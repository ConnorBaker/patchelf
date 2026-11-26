"""A shared file-backed note owner and path spelling in a versioned GNU library."""
from pathlib import Path
import hashlib
import runpy
import struct


SOURCE = runpy.run_path(str(Path(__file__).resolve().parents[1] / "replay.py"))["SOURCE"]
TYPE = 0x63a86cb6


def _programs(data):
    ph, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    return [(p, struct.unpack_from("<IIQQQQQQ", data, p)) for p in range(ph, ph+count*stride, stride)]


def sources(directory, *, dependency_owner=False, descriptor_size=None):
    data = bytearray(SOURCE.read_bytes())
    assert hashlib.sha256(data).hexdigest() == "8bd245f9a97429ed37b754ed019e5335369893df60b76612bf4ee5833b2a81f1"
    sh, = struct.unpack_from("<Q", data, 40)
    stride, _, labels = struct.unpack_from("<HHH", data, 58)
    strings = sh+stride*labels
    pool, original_length = struct.unpack_from("<QQ", data, strings+24)
    assert pool+original_length == len(data)
    ps = _programs(data)
    (load_at, load), = [(p,r) for p,r in ps if r[0] == 1 and r[2] <= pool < r[2]+r[5]]
    (_, dynamic), = [(p,r) for p,r in ps if r[0] == 2]
    (note_at, _), = [(p,r) for p,r in ps if r[0] == 4]
    data += bytes(-len(data)%4)
    note = len(data)
    if descriptor_size is None:
        spelling = note+12
        extent = 24
        data += struct.pack("<III", 6, 4, TYPE) + b"NopeX\0\0\0aa\0\0"
    else:
        assert dependency_owner and descriptor_size in (4, 6)
        spelling = note+20
        extent = 20 + (descriptor_size+3)//4*4
        data += struct.pack("<III", 6, descriptor_size, TYPE) + b"Other\0\0\0NopeX\0\0\0"
    length = len(data)-pool
    struct.pack_into("<Q", data, strings+32, length)
    struct.pack_into("<QQ", data, load_at+32, len(data)-load[2], len(data)-load[2])
    for pos in range(dynamic[2],dynamic[2]+dynamic[5],16):
        k, = struct.unpack_from("<Q",data,pos)
        if k == 0:
            break
        if k == 10:
            struct.pack_into("<Q",data,pos+8,length)
        if dependency_owner and k == 1:
            struct.pack_into("<Q",data,pos+8,spelling-pool)
        if not dependency_owner and k == 29:
            struct.pack_into("<QQ",data,pos,15,note+12-pool)
    if dependency_owner:
        count, = struct.unpack_from("<H",data,60)
        verneed, = [s for s in range(sh,sh+count*stride,stride)
                    if struct.unpack_from("<I",data,s+4)[0] == 0x6ffffffe]
        record, = struct.unpack_from("<Q",data,verneed+24)
        version, records, prior = struct.unpack_from("<HHI",data,record)
        assert (version,records) == (1,1) and data[pool+prior:pool+prior+10] == b"libdep.so\0"
        struct.pack_into("<I",data,record+4,spelling-pool)
    files = {key: directory/f"{key}.so" for key in ("nomap","overlap")}
    files["nomap"].write_bytes(data)
    va = load[3]+note-load[2]
    struct.pack_into("<IIQQQQQQ",data,note_at,4,4,note,va,va,extent,extent,4)
    files["overlap"].write_bytes(data)
    return files


def read_note(file):
    """Read the first note at the elected PT_NOTE of this linked fixture independently."""
    data = file.read_bytes()
    (note,) = [r for _,r in _programs(data) if r[0] == 4]
    pos = note[2]
    n, d, kind = struct.unpack_from("<III", data, pos)
    start = pos+((12+n+3)//4)*4
    assert start+d <= pos+note[5]
    return kind, data[pos+12:pos+12+n], data[start:start+d]
