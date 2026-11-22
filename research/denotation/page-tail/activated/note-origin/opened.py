"""Read PT_NOTE memory from glibc's freshly opened object and its live PHT."""
import ctypes
import json
import os
import struct
import sys

dso = ctypes.CDLL(os.path.abspath(sys.argv[1]), mode=os.RTLD_LAZY)
sampled = ctypes.c_ubyte.in_dll(dso, "sampled")
libc = ctypes.CDLL(None)
libc.dlinfo.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
phdr = ctypes.c_void_p()
count = libc.dlinfo(dso._handle, 11, ctypes.byref(phdr))  # RTLD_DI_PHDR
assert count > 0
rows = [struct.unpack("<IIQQQQQQ", ctypes.string_at(phdr.value+56*i, 56)) for i in range(count)]
link_map = ctypes.c_void_p()
assert libc.dlinfo(dso._handle, 2, ctypes.byref(link_map)) == 0  # RTLD_DI_LINKMAP
bias = ctypes.c_ulong.from_address(link_map.value).value
notes = [ctypes.string_at(bias+r[3], r[6]).hex() for r in rows if r[0] == 4]
print(json.dumps({"symbol": sampled.value, "notes": notes}))
