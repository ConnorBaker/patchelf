"""Observe a loaded ELF's active DYNAMIC address, GOT[0] and exported byte on glibc."""
import ctypes as c
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys


class LinkMap(c.Structure):
    _fields_ = [("bias", c.c_size_t), ("name", c.c_char_p), ("dynamic", c.c_void_p)]


path = Path(sys.argv[1]).resolve()
data = path.read_bytes()
object_handle = c.CDLL(str(path))
dlinfo = c.CDLL(None).dlinfo
dlinfo.argtypes = [c.c_void_p, c.c_int, c.POINTER(c.POINTER(LinkMap))]
link = c.POINTER(LinkMap)()
if dlinfo(object_handle._handle, 2, c.byref(link)) != 0:  # RTLD_DI_LINKMAP
    raise RuntimeError("dlinfo failed")

bias = link.contents.bias
dyn = link.contents.dynamic - bias
symbols = subprocess.check_output(["readelf", "-Ws", path], text=True)
got, = {int(row.split()[1], 16) for row in symbols.splitlines()
        if row.split() and row.split()[-1] == "_GLOBAL_OFFSET_TABLE_"}
obj = c.c_ubyte.in_dll(object_handle, "second_need")
obj_va = c.addressof(obj) - bias

def permissions(va):
    for row in Path("/proc/self/maps").read_text().splitlines():
        interval, flags, *_ = row.split()
        lo, hi = (int(v, 16) for v in interval.split("-"))
        if lo <= bias + va < hi:
            return flags
    raise ValueError("unmapped observation")

offset = struct.unpack_from("<Q", data, 32)[0]
size, count = struct.unpack_from("<HH", data, 54)
headers = [struct.unpack_from("<II6Q", data, offset + i * size) for i in range(count)]
decl, = [h for h in headers if h[0] == 2]
relro, = [h for h in headers if h[0] == 0x6474e552]
print(json.dumps(dict(sha256=hashlib.sha256(data).hexdigest(), guest=object_handle.answer(),
                      exported=obj.value, exportedVA=obj_va, linkMapDynamic=dyn,
                      declaredDynamic=decl[3], gotVA=got, liveGot0=c.c_uint64.from_address(bias + got).value,
                      nominallyProtected=relro[3] <= dyn and dyn + decl[6] <= relro[3] + relro[6],
                      observedPermissions={key: permissions(va) for key, va in
                                           [("dynamic", dyn), ("got", got), ("object", obj_va)]})))
