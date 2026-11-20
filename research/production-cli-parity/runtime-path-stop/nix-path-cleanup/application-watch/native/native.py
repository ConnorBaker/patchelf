"""Observe one file in a fresh Linux process using the AArch64 accessor and glibc link_map."""
import ctypes as C
import json
import os
import struct
import sys
from pathlib import Path

def observe(path, mode, extra=()):
    handle=C.CDLL(None)
    def fn(name, ret, *args):
        f=getattr(handle,name);f.argtypes=args;f.restype=ret
        return f
    dlopen=fn('dlopen',C.c_void_p,C.c_char_p,C.c_int)
    err=fn('dlerror',C.c_char_p)
    info=fn('dlinfo',C.c_int,C.c_void_p,C.c_int,C.POINTER(C.c_void_p))
    sym=fn('dlsym',C.c_void_p,C.c_void_p,C.c_char_p)
    close=fn('dlclose',C.c_int,C.c_void_p)
    obj=dlopen(os.fsencode(path.resolve()),os.RTLD_LOCAL|{'lazy':os.RTLD_LAZY,'now':os.RTLD_NOW}[mode])
    if not obj:raise RuntimeError(err())
    lm=C.c_void_p()
    if info(obj,2,C.byref(lm)):raise RuntimeError(err())
    pc=sym(obj,b'read_hash')
    if not pc:raise RuntimeError(err())
    with open('/proc/self/mem','rb',buffering=0) as mem:
        read=lambda addr,n: os.pread(mem.fileno(),n,addr)
        base,_,dyn=struct.unpack('<QQQ',read(lm.value,24))
        adr,load,ret=struct.unpack('<III',read(pc,12))
        assert adr&0x9f00001f==0x10000001 and (load,ret)==(0x38604820,0xd65f03c0)
        imm=((adr>>5&0x7ffff)<<2)|(adr>>29&3)
        if imm&0x100000:imm-=0x200000
        watched=pc+imm
        reader=C.CFUNCTYPE(C.c_uint,C.c_uint)(pc)
        observed=bytes(reader(i) for i in range(32))
        assert observed==read(watched,32)
        rows=[]
        for i in range(4096):
            k,v=struct.unpack('<QQ',read(dyn+i*16,16))
            if k==0:break
            rows.append((k,v))
        else:raise ValueError("missing live terminator")
        tags=dict(rows);pool=tags[5]; pool=pool if pool>=base else base+pool
        assert tags[10] < (1<<20)
        strings=read(pool,tags[10]);paths=[]
        for tag,value in rows:
            if tag in (15,29):
                paths.append([tag,strings[value:strings.index(0,value)].decode('ascii')])
        result=dict(read_hash_va=pc-base,watch_va=watched-base,index0_to31_hex=observed.hex(),
                    dynamic_va=dyn-base,pool_va=pool-base,paths=paths,
                    extra=[read(base+v,n).hex() for v,n in extra])
    if close(obj):raise RuntimeError(err())
    return result
if __name__=='__main__':
    print(json.dumps(observe(Path(sys.argv[2]),sys.argv[1],[tuple(map(int,x.split(','))) for x in sys.argv[3:]]),sort_keys=True))
