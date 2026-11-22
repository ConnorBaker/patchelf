"""Report actions registered by one local library in an isolated process."""
import ctypes
from pathlib import Path
import sys
import resource

path = Path(sys.argv[1]).resolve()
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
dl = ctypes.CDLL(None)
assert dl.prctl(4, 0, 0, 0, 0) == 0
dl.dlopen.argtypes = [ctypes.c_char_p, ctypes.c_int]
dl.dlopen.restype = ctypes.c_void_p
dl.dlsym.argtypes = [ctypes.c_void_p, ctypes.c_char_p]
dl.dlsym.restype = ctypes.c_void_p
dl.dlclose.argtypes = [ctypes.c_void_p]
dl.dlerror.restype = ctypes.c_char_p
handle = dl.dlopen(bytes(path), 2)
if not handle:
    raise RuntimeError(dl.dlerror())
assert str(path) in Path("/proc/self/maps").read_text()
read = ctypes.CFUNCTYPE(ctypes.c_int)(dl.dlsym(handle, b"initialized_value"))
arm = ctypes.CFUNCTYPE(None, ctypes.POINTER(ctypes.c_int))(dl.dlsym(handle, b"observe_finalization"))
initialized = read()
finalized = ctypes.c_int()
arm(ctypes.byref(finalized))
assert dl.dlclose(handle) == 0
assert str(path) not in Path("/proc/self/maps").read_text()
print(initialized, finalized.value)
