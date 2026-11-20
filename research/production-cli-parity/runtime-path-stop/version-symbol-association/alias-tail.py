"""Keep declared version bytes and place the original runtime version vector after DT_NULL."""
import argparse
from pathlib import Path
import struct

p = argparse.ArgumentParser(description=__doc__)
for arg in ("source", "target", "output"):
    p.add_argument(arg, type=Path)
a = p.parse_args()

def view(data):
    ph, sh = struct.unpack_from("<QQ", data, 32)
    pw, pn, sw, sn = struct.unpack_from("<HHHH", data, 54)
    headers = [struct.unpack_from("<II6Q", data, ph + i * pw) for i in range(pn)]
    sections = [struct.unpack_from("<II4QII2Q", data, sh + i * sw) for i in range(sn)]
    dyn, = [h for h in headers if h[0] == 2]
    tags = {}
    for pos in range(dyn[2], dyn[2] + dyn[5], 16):
        tag, val = struct.unpack_from("<QQ", data, pos)
        if tag == 0:
            break
        tags[tag] = (pos + 8, val)
    else:
        raise ValueError("missing dynamic terminator")
    def offset(addr, size):
        h, = [h for h in headers if h[0] == 1 and h[3] <= addr and addr + size <= h[3] + h[5]]
        return h[2] + addr - h[3]
    syms, = [s for s in sections if s[1] == 11 and s[3] == tags[6][1]]
    nominal, = [s for s in sections if s[1] == 0x6fffffff]
    width = 2 * (syms[5] // syms[9])
    assert nominal[5] == width
    return dyn, tags[0x6ffffff0], pos, offset, width, nominal

src = a.source.read_bytes()
out = bytearray(a.target.read_bytes())
_, (_, va), _, old_offset, width, old_section = view(src)
dyn, (ptr, _), null, offset, n, sec = view(out)
assert width == n and src[old_section[4]:old_section[4] + width] == out[sec[4]:sec[4] + n]
vector = src[old_offset(va, n):old_offset(va, n) + n]
dest = null + 16
assert dest + n <= dyn[2] + dyn[5] and out[dest:dest + n] == bytes(n)
addr = dyn[3] + dest - dyn[2]
assert offset(addr, n) == dest
out[dest:dest + n] = vector
struct.pack_into("<Q", out, ptr, addr)
assert src[old_section[4]:old_section[4] + width] == out[sec[4]:sec[4] + n]
with a.output.open("xb") as f:
    f.write(out)
print(f"retargeted {n} bytes from VA {va:#x} to VA {addr:#x}, file offset {dest:#x}")
