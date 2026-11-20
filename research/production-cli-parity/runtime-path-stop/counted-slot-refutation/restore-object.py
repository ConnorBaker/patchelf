"""Construct a byte-preserving alternative on the fixture with two DYNAMIC origins."""
import argparse
from pathlib import Path
import struct

def sections(data):
    off, = struct.unpack_from("<Q", data, 40)
    step, count = struct.unpack_from("<HH", data, 58)
    return [struct.unpack_from("<II4QII2Q", data, off+i*step) for i in range(count)]

def segments(data):
    off, = struct.unpack_from("<Q", data, 32)
    step, count = struct.unpack_from("<HH", data, 54)
    return [struct.unpack_from("<II6Q", data, off+i*step) for i in range(count)]

def dynpool(data):
    rows = sections(data)
    dyn, = [s for s in rows if s[1] == 6]
    return dyn, rows[dyn[6]]

p = argparse.ArgumentParser(description=__doc__)
for arg in ["source", "moved", "operand", "result"]:
    p.add_argument(arg, type=Path)
a = p.parse_args()
src, moved, raw = a.source.read_bytes(), bytearray(a.moved.read_bytes()), a.operand.read_bytes()
_, old = dynpool(src)
dyn, pool = dynpool(moved)
assert pool[5] == old[5]+len(raw)+1 and pool[4] != old[4]
assert moved[pool[4]+old[5]:pool[4]+pool[5]] == raw+b"\0"
moved[pool[4]:pool[4]+old[5]] = src[old[4]:old[4]+old[5]]
ph = segments(moved)
runtime, = [r for r in ph if r[0] == 2]
locations = {dyn[4]}
for page in (4096, 8192):
    layers = [r for r in ph if r[0] == 1]
    assert all(r[2] % page == r[3] % page for r in layers)
    covers = [r for r in layers if r[3]//page <= runtime[3]//page < (r[3]+r[5]+page-1)//page]
    r = covers[-1]
    locations.add(r[2]//page*page+runtime[3]-r[3]//page*page)
for start in locations:
    path_rows = []
    for at in range(start, start+runtime[5], 16):
        tag, = struct.unpack_from("<Q", moved, at)
        if not tag:
            break
        if tag in (15,29):
            path_rows.append(at)
    site, = path_rows
    struct.pack_into("<Q", moved, site+8, old[5])
a.result.write_bytes(moved)
