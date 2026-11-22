"""Observe the interpreted search-path spelling and memory protection on Linux/glibc."""
import ctypes
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def loaded(file):
    lib = ctypes.CDLL(str(file), mode=2)
    libc = ctypes.CDLL(None)
    word = ctypes.c_uint64
    link = ctypes.POINTER(word)()
    libc.dlinfo.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
    assert libc.dlinfo(lib._handle, 2, ctypes.byref(link)) == 0  # RTLD_DI_LINKMAP
    bias = link[0]
    table = ctypes.cast(link[2], ctypes.POINTER(word))  # struct link_map::l_ld
    tags = {}
    for i in range(1024):
        tag, value = table[2*i], table[2*i+1]
        if tag == 0:
            break
        tags.setdefault(tag, []).append(value)
    else:
        raise ValueError("unterminated runtime DYNAMIC")
    pool, = tags[5]
    index, = tags[15]
    [area] = [line.split() for line in Path("/proc/self/maps").read_text().splitlines()
              if int(line.split("-",1)[0],16) <= pool <
              int(line.split("-",1)[1].split()[0],16)]
    assert Path(area[-1]).samefile(file)
    path = ctypes.string_at(pool+index).decode()
    needed = [ctypes.string_at(pool+i).decode() for i in tags[1]]
    return dict(strtab_rva=pool-bias, permissions=area[1], rpath=path, needed=needed)


def compare(files):
    with tempfile.TemporaryDirectory(prefix="patchelf-pool-rights-") as tmp:
        output = {}
        for label,source in files.items():
            dest = Path(tmp)/label
            shutil.copyfile(source, dest)
            result = subprocess.check_output([sys.executable,"-IS",__file__,"child",dest])
            output[label] = json.loads(result)
        return output


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "child":
        print(json.dumps(loaded(Path(sys.argv[2]))))
    else:
        original, earlier, moved = map(Path, sys.argv[1:])
        print(json.dumps(compare(dict(original=original, earlier=earlier, moved=moved)),indent=2))
