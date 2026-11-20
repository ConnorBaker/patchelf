import ctypes
import sys
fn=ctypes.CDLL(sys.argv[1]).read_hash
fn.argtypes=[ctypes.c_uint]
fn.restype=ctypes.c_uint
print(bytes(fn(i) for i in range(32)).hex())
