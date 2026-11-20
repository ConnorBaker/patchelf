import ctypes
import json
import sys

try:
    library = ctypes.CDLL(sys.argv[1])
except OSError as error:
    print(json.dumps({"error": str(error)}))
else:
    library.chosen.argtypes = []
    library.chosen.restype = ctypes.c_int
    print(json.dumps({"result": library.chosen()}))
