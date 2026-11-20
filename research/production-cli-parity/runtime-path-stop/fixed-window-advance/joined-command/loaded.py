"""Observe the actual provider and count path declarations via the glibc link map."""
import ctypes, json, sys
from ctypes import POINTER, Structure, c_char_p, c_longlong, c_ulonglong, c_void_p
class Dyn(Structure):
    _fields_=[('tag',c_longlong),('value',c_ulonglong)]
class LinkMap(Structure):
    _fields_=[('base',c_ulonglong),('file',c_char_p),('dynamic',POINTER(Dyn))]
obj=ctypes.CDLL(sys.argv[1])
p=POINTER(LinkMap)()
assert ctypes.CDLL(None).dlinfo(c_void_p(obj._handle),2,ctypes.byref(p))==0
count=0
for row in p.contents.dynamic:
    if row.tag==0:break
    count+=row.tag in [15,29]
print(json.dumps({'provider':obj.stub(),'paths':count}))
