import ctypes
import hashlib
import json
import sys
from pathlib import Path

def inspect(name):
    path = Path(name).resolve()
    lib = ctypes.CDLL(str(path))
    dl = ctypes.CDLL(None)
    dl.dlvsym.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    dl.dlvsym.restype = ctypes.c_void_p
    args = (lib._handle, b'crc32_z')
    selected = dl.dlvsym(*args, b'ZLIB_1.2.9')
    record = b'patchelf'
    fn = ctypes.CFUNCTYPE(ctypes.c_ulong, ctypes.c_ulong, ctypes.c_char_p, ctypes.c_size_t)(selected)
    lib.zlibVersion.restype = ctypes.c_char_p
    return dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(), version=lib.zlibVersion().decode(),
                crc32_z_1_2_9=fn(0, record, len(record)), crc32_z_at_1_2_12=bool(dl.dlvsym(*args, b'ZLIB_1.2.12')))

print(json.dumps(inspect(sys.argv[1])))
