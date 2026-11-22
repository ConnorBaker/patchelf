"""Read the same exported byte from a stopped Linux main and a freshly dlopened DSO."""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import runpy
import signal
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def file_position(elf):
    rows = subprocess.check_output(["readelf", "--dyn-syms", "--wide", elf], text=True).splitlines()
    symbol, = [r.split() for r in rows if r.split()[-1:] == ["sampled"]]
    assert symbol[2:4] == ["1", "OBJECT"]
    address = int(symbol[1], 16)
    image = elf.read_bytes()
    phoff, = struct.unpack_from("<Q", image, 32)
    stride, count = struct.unpack_from("<HH", image, 54)
    loads = [struct.unpack_from("<IIQQQQQQ", image, phoff + i * stride) for i in range(count)]
    load, = [p for p in loads if p[0] == 1 and p[3] <= address < p[3] + p[6]]
    assert load[2] == 0 and address >= load[3] + load[5]
    return address - load[3]


def kernel_read(path, offset):
    child = os.fork()
    if child == 0:
        try:
            if ctypes.CDLL(None).ptrace(0, 0, None, None) == 0:  # PTRACE_TRACEME
                os.execv(path, [str(path)])
        finally:
            os._exit(121)
    _, status = os.waitpid(child, 0)
    if not os.WIFSTOPPED(status):
        raise RuntimeError(f"child failed before the exec stop ({status})")
    try:
        assert os.WSTOPSIG(status) == signal.SIGTRAP
        maps = Path(f"/proc/{child}/maps").read_text().splitlines()
        first, = [l for l in maps if l.endswith(" " + str(path)) and int(l.split()[2], 16) == 0]
        address = int(first.split("-")[0], 16) + offset
        with open(f"/proc/{child}/mem", "rb", buffering=0) as mem:
            mem.seek(address)
            value, = mem.read(1)
        return value
    finally:
        os.kill(child, signal.SIGKILL)
        os.waitpid(child, 0)


def glibc_read(path):
    lib = ctypes.CDLL(str(path), mode=os.RTLD_NOW)
    return dict(byte=ctypes.c_ubyte.in_dll(lib, "sampled").value, provider=lib.packaged_provider())


def checks(work):
    fitted = next(p for p in HERE.parents if p.name == "fitted-bits")
    original = runpy.run_path(str(HERE / "package.py"))["make"](fitted, work / "package")
    base = original.read_bytes()
    offset = file_position(original)
    assert offset == len(base) - 1 and base[offset] == 53
    rows = {}
    for label, index, byte in [("original", 30, 53), ("path", 8, 53), ("pathAndObject", 8, 74)]:
        data = bytearray(base)
        struct.pack_into("<Q", data, 448, index)
        data[offset] = byte
        path = original.parent / (label + ".elf")
        path.write_bytes(data)
        path.chmod(0o755)
        env = {k: v for k, v in os.environ.items() if k not in ("LD_LIBRARY_PATH", "LD_PRELOAD")}
        glibc = json.loads(subprocess.check_output([sys.executable, "-B", __file__, "--dlopen", path],
                                                    cwd=path.parent, env=env))
        linux = kernel_read(path, offset)
        assert linux == byte and glibc == {"byte": 0, "provider": 35 if index == 30 else 99}
        rows[label] = dict(elf=hashlib.sha256(data).hexdigest(), file=data[offset], linux=linux, glibc=glibc)
    return dict(physicalPosition=offset, observations=rows)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--dlopen"]:
        print(json.dumps(glibc_read(Path(sys.argv[2]))))
    else:
        with TemporaryDirectory() as w:
            print(json.dumps(checks(Path(w)), indent=2, sort_keys=True))
