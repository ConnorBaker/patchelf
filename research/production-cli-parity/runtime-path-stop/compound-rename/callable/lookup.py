"""Run each lookup in the newly opened shared object."""
import ctypes
import json
import sys
obj = ctypes.CDLL(sys.argv[1])
values = {}
for name in sys.argv[2:]:
    try:
        function = getattr(obj, name)
    except AttributeError:
        values[name] = None
        continue
    function.argtypes = []
    function.restype = ctypes.c_int
    values[name] = function()
print(json.dumps(values))
