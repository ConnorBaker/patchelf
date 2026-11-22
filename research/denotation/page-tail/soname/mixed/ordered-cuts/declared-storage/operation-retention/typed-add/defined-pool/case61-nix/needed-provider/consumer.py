import ctypes as c
import os
from pathlib import Path
import subprocess
import sys

mode, subject, root, suffix, member = sys.argv[1:]
so = c.CDLL(subject, mode=os.RTLD_LOCAL | os.RTLD_NOW)
so.read_hash.argtypes = [c.c_uint]
key = bytes(so.read_hash(i) for i in range(32))
assert so.answer() == 47 and len(key) == 32
print(key.decode(), flush=True)
if mode == "bytes":
    sys.exit()
p = Path(root) / (key.decode() + "-" + suffix) / member
if mode == "command":
    try:
        print(subprocess.check_output([p, "--version"], text=True).strip())
    except FileNotFoundError:
        sys.exit(44)
elif mode == "library":
    try:
        lib = c.CDLL(str(p), mode=os.RTLD_LOCAL | os.RTLD_NOW)
    except OSError:
        if not p.exists():
            sys.exit(44)
        raise
    print(lib.package_result())
else:
    raise ValueError(mode)
