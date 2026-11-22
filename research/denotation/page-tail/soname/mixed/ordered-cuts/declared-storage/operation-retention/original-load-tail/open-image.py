"""Read the old image-relative address in one fresh glibc process."""
import ctypes as c
from pathlib import Path
import sys

path, start, length = sys.argv[1:]
lib = c.CDLL(str(Path(path).resolve()))
rt = c.CDLL(None)
maps = c.POINTER(c.c_size_t)()
rt.dlinfo.argtypes = [c.c_void_p, c.c_int, c.c_void_p]
assert rt.dlinfo(lib._handle, 2, c.byref(maps)) == 0
print(c.string_at(maps[0] + int(start), int(length)).hex())
