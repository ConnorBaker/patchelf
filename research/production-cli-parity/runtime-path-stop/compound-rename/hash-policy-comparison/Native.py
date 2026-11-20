import ctypes,json,sys
z=ctypes.CDLL(sys.argv[1]);out={}
for n in sys.argv[2:]:
 try:out[n]=getattr(z,n)()
 except AttributeError:out[n]=None
print(json.dumps(out))
