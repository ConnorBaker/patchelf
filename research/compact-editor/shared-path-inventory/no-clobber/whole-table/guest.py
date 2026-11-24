"""Load the package and read its old file table, current link map and provider."""
import ctypes as c
import json
import os
from pathlib import Path
import sys

file, size = sys.argv[1], int(sys.argv[2])
runtime = c.CDLL(None)
runtime.dlopen.argtypes = [c.c_char_p, c.c_int]
runtime.dlopen.restype = c.c_void_p
runtime.dlinfo.argtypes = [c.c_void_p, c.c_int, c.c_void_p]
handle = runtime.dlopen(os.fsencode(file), os.RTLD_LAZY if sys.argv[3:] == ['lazy'] else os.RTLD_NOW)
assert handle, "dlopen failed"
dll = c.CDLL(None, handle=handle)
buf = c.create_string_buffer(size)
assert dll.read_original_dynamic(buf,size) == size
# The first four fields of glibc's public struct link_map.
class Link(c.Structure):
    _fields_ = [('bias',c.c_size_t),('name',c.c_char_p),('dynamic',c.c_size_t),('next',c.c_void_p)]
link = c.POINTER(Link)()
assert runtime.dlinfo(handle, 2, c.byref(link)) == 0
dynamic = link.contents.dynamic
pairs=[]
for i in range(4096):
    row = (c.c_uint64*2).from_address(dynamic+16*i)
    if not row[0]: break
    pairs.append(tuple(row))
else: raise AssertionError('unterminated runtime DYNAMIC')
strtab = dict(pairs)[5]
bias = link.contents.bias
relative = strtab < bias
strings = strtab + (bias if relative else 0)
live = [(tag, c.string_at(strings+n).decode()) for tag,n in pairs if tag in (1,14,29)]
area = next(line for line in Path('/proc/self/maps').read_text().splitlines()
            if (ends := line.split()[0].split('-')) and int(ends[0],16)<=dynamic<int(ends[1],16))
try: answer = dll.extra_answer()
except AttributeError: answer = None
try: called = dll.call_version_provider()
except AttributeError: called = None
try: compiled = dll.stored_pointer_adjusted()
except AttributeError: compiled = None
try:
    dll.stored_first_operand.restype = c.c_long
    first = dll.stored_first_operand()
except AttributeError: first = None
known = runtime.dlopen(b'libnewname.so.1', os.RTLD_NOLOAD | os.RTLD_NOW)
print(json.dumps({'loaded_by_soname':known == handle,'called':called,'compiled_first':first,'compiled_strtab_adjusted':compiled,'fixed':buf.raw.hex(),'active_va':dynamic-bias,'raw_strtab_relative':relative,
                  'active_mode':area.split()[1], 'live':live,'provider':answer}))
