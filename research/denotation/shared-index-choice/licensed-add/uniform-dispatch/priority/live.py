"""Read the loaded DSO in a fresh process. Output provider, object, wider client, two PHT bytes."""
import ctypes as C
import sys
class DlInfo(C.Structure):
    _fields_=[("path",C.c_char_p),("base",C.c_void_p),("symbol",C.c_char_p),("address",C.c_void_p)]
h=C.CDLL(sys.argv[1])
link=C.CDLL(None).dladdr
link.argtypes=[C.c_void_p,C.POINTER(DlInfo)]
record=DlInfo()
assert link(C.cast(h.value,C.c_void_p),C.byref(record)) and record.base
print(h.value(),C.c_uint8.in_dll(h,"watch").value,C.c_uint16.in_dll(h,"watch").value,
      *C.string_at(record.base+(int(sys.argv[2]) if len(sys.argv)>2 else 128),2))
