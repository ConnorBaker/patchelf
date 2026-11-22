"""Read the instruction-derived VA in this process; the symbol table never elects it."""
from pathlib import Path
import ctypes as c
import json
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parent))
from realize import entry_load

path = Path(sys.argv[1]).resolve()
_,_,va = entry_load(path.read_bytes())
lib = c.CDLL(str(path),mode=os.RTLD_NOW|os.RTLD_LOCAL)
process = c.CDLL(None)
ptr = c.POINTER(c.c_size_t)()
process.dlinfo.argtypes = [c.c_void_p,c.c_int,c.c_void_p]
assert process.dlinfo(lib._handle,2,c.byref(ptr)) == 0
addr = ptr[0]+va
source_object = bytes((c.c_ubyte*96).in_dll(lib,"_start")).hex()
maps = Path("/proc/self/maps").read_text().splitlines()
def locate(address):
    row, = [s for s in maps if int(s.split("-",1)[0],16)<=address<int(s.split()[0].split("-")[1],16)]
    bounds,perms,offset,dev,ino,*name=row.split()
    start=int(bounds.split("-")[0],16)
    return (perms, int(offset,16)+address-start, Path(" ".join(name)).name)
perms,offset,owner=locate(addr)
assert owner==path.name
try:
    dep=c.c_int.in_dll(lib,"package_observation")
    provider=(dep.value,locate(c.addressof(dep))[2])
except ValueError:
    provider=None
print(json.dumps(dict(va=va,byte=c.c_ubyte.from_address(addr).value,perms=perms,
                      mappingFileOffset=offset,object96=source_object,provider=provider)))
