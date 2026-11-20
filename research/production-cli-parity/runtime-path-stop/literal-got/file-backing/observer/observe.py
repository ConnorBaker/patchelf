"""Observe the exported AArch64 load instructions and the glibc-selected DYNAMIC."""
import ctypes as C
import json
import os
import struct
import sys
from pathlib import Path

def function(lib, name, result, *args):
    f = getattr(lib, name)
    f.argtypes = args
    f.restype = result
    return f

def main(mode, file):
    lib = C.CDLL(None)
    dlopen = function(lib, "dlopen", C.c_void_p, C.c_char_p, C.c_int)
    dlerror = function(lib, "dlerror", C.c_char_p)
    dlinfo = function(lib, "dlinfo", C.c_int, C.c_void_p, C.c_int, C.POINTER(C.c_void_p))
    dlsym = function(lib, "dlsym", C.c_void_p, C.c_void_p, C.c_char_p)
    dlclose = function(lib, "dlclose", C.c_int, C.c_void_p)
    h = dlopen(os.fsencode(file.resolve()), os.RTLD_LOCAL | {"now":os.RTLD_NOW,"lazy":os.RTLD_LAZY}[mode])
    if not h:
        raise RuntimeError(dlerror())
    lm = C.c_void_p()
    if dlinfo(h, 2, C.byref(lm)):  # RTLD_DI_LINKMAP
        raise RuntimeError(dlerror())
    with open("/proc/self/mem", "rb", buffering=0) as mem:
        read = lambda at, size: os.pread(mem.fileno(), size, at)
        base, _, dyn = struct.unpack("<QQQ", read(lm.value, 24))
        rows = []
        for i in range(4096):
            tag, value = struct.unpack("<QQ", read(dyn + i*16, 16))
            if tag == 0: break
            rows.append((tag, value))
        else: raise ValueError("no live DYNAMIC terminator")
        tags = dict(rows)
        if tags.get(10, 0) > 1048576: raise ValueError("unexpected string table size")
        pool = tags[5]
        # DT_STRTAB can be absolute after glibc has adjusted the live table.
        if pool < base: pool += base
        strings = read(pool, tags[10])
        paths = []
        for tag, at in rows:
            if tag in (15,29):
                end = strings.index(0, at)
                paths.append([tag, strings[at:end].hex()])
        def exported(name):
            pc = dlsym(h, name.encode())
            if not pc: raise RuntimeError(dlerror())
            adrp, ldr = struct.unpack("<II", read(pc, 8))
            assert adrp & 0x9f00001f == 0x90000000 and ldr & 0xffc003ff == 0xf9400000
            immediate = (adrp >> 29 & 3) | ((adrp >> 5 & 0x7ffff) << 2)
            if immediate & 0x100000: immediate -= 0x200000
            slot = (pc & ~4095) + (immediate << 12) + ((ldr >> 10 & 4095) * 8)
            mapped, = struct.unpack("<Q", read(slot, 8))
            result = C.CFUNCTYPE(C.c_uint64)(pc)()
            assert mapped == result
            return {"code_va":pc-base, "read_va":slot-base, "word":mapped, "call":result}
        result = dict(dynamic_va=dyn-base, path_rows=paths,
                      read_root=exported("read_root"), read_marker=exported("read_marker"))
    if dlclose(h): raise RuntimeError(dlerror())
    print(json.dumps(result, sort_keys=True))
if __name__ == "__main__": main(sys.argv[1], Path(sys.argv[2]))
