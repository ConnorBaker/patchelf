from pathlib import Path
import ctypes as c, sys, struct

p = Path(sys.argv[1])
mode = int(sys.argv[2])
lib = c.CDLL(str(p.resolve()))
rt = c.CDLL(None)
rt.dlvsym.restype = c.c_void_p
rt.dlvsym.argtypes = (c.c_void_p, c.c_char_p, c.c_char_p)
L = c.POINTER(c.c_size_t)()
rt.dlinfo.argtypes = [c.c_void_p, c.c_int, c.c_void_p]
assert rt.dlinfo(lib._handle, 2, c.byref(L)) == 0
b = p.read_bytes()
(start,) = struct.unpack_from("<Q", b, 32)
(n,) = struct.unpack_from("<H", b, 56)
rows = [struct.unpack_from("<II6Q", b, start + 56 * i) for i in range(n)]
h = next(row for row in rows if row[0] == mode and row[5] == 32)
note = c.string_at(L[0] + h[3], 32)
print(
    bool(rt.dlvsym(lib._handle, b"ffi_call", b"LIBFFI_BASE_8.0")),
    note.hex(),
    flush=True,
)
