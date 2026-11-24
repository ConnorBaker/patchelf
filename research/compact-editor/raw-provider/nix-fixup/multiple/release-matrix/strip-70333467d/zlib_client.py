from ctypes import CDLL, POINTER, byref, c_char_p, c_int, c_ulong, c_void_p, create_string_buffer
import sys
dso = CDLL(sys.argv[1])
dso.zlibVersion.restype = c_char_p
dso.compress2.argtypes = [c_void_p, POINTER(c_ulong), c_void_p, c_ulong, c_int]
dso.uncompress.argtypes = [c_void_p, POINTER(c_ulong), c_void_p, c_ulong]
sample = bytes(range(256))*257
encoded = create_string_buffer(len(sample)+256)
length = c_ulong(len(encoded))
assert dso.compress2(encoded, byref(length), sample, len(sample), 9) == 0
decoded = create_string_buffer(len(sample))
size = c_ulong(len(sample))
assert dso.uncompress(decoded, byref(size), encoded, length) == 0
assert decoded.raw == sample
sys.stdout.buffer.write(dso.zlibVersion()+b'\n'+encoded.raw[:length.value])
