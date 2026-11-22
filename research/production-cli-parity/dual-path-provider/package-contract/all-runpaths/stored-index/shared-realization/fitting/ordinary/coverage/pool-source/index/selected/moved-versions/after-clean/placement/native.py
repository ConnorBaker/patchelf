"""Run one read-only consumer in a fresh process with core dumps disabled."""
import ctypes as c
import hashlib
import json
import os
import resource
import sys

resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
lib = c.CDLL(os.path.abspath(sys.argv[1]), mode=os.RTLD_NOW | os.RTLD_LOCAL)
size = c.c_size_t
ptr = c.c_void_p

def bind(name, args, result):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = result
    return f

version = bind("ZSTD_versionNumber", [], c.c_uint)()
bound = bind("ZSTD_compressBound", [size], size)
compress = bind("ZSTD_compress", [ptr, size, ptr, size, c.c_int], size)
decompress = bind("ZSTD_decompress", [ptr, size, ptr, size], size)
is_error = bind("ZSTD_isError", [size], c.c_uint)
data = (b"original version lookup for a relocatable libzstd\n" * 320)[:15000]
output = c.create_string_buffer(bound(len(data)))
count = compress(output, len(output), data, len(data), 3)
assert not is_error(count)
decoded = c.create_string_buffer(len(data))
written = decompress(decoded, len(decoded), output, count)
assert not is_error(written) and written == len(data) and decoded.raw == data
print(json.dumps(dict(version=version, input=len(data), compressed=count,
                      decoded_sha256=hashlib.sha256(decoded.raw).hexdigest())))
