import ctypes, json, sys
lib=ctypes.CDLL(sys.argv[1]); dl=ctypes.CDLL(None)
ver=dl.dlvsym
ver.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_char_p]
ver.restype=ctypes.c_void_p
fn=ctypes.CFUNCTYPE(ctypes.c_int)
values={name:getattr(lib,name)() for name in ['alpha','beta','dual']}
for version in [b'V1',b'V2']:
 address=ver(lib._handle,b'dual',version)
 assert address
 values['dual@'+version.decode()]=fn(address)()
values['missing']=hasattr(lib,'absent')
assert values==dict(alpha=17,beta=29,dual=42,missing=False,**{'dual@V1':41,'dual@V2':42})
print(json.dumps(values,sort_keys=True))
