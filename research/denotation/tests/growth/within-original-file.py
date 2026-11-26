"""A fixed-size witness on the compact GNU AArch64 old.so suffix-alias fixture."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import runpy
import subprocess
import shutil
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "theory/tests"))
from replacement_command import alias_case, call_alias, path
from needed_wire import THEORY, fixture, run, tags


def fixed_reads(file, call_value):
    code = """import ctypes, sys
dso = ctypes.CDLL(sys.argv[1])
base = ctypes.cast(dso.call, ctypes.c_void_p).value - int(sys.argv[2])
print(ctypes.string_at(base+0x260, 24).hex(), ctypes.c_ubyte.from_address(base+817).value)
"""
    return run(sys.executable, "-c", code, file, str(call_value)).stdout.split()


def displace(src, dest):
    old = src.read_bytes()
    phoff, shoff = struct.unpack_from("<QQ", old, 32)
    phent, phnum, shent, shnum, shstr = struct.unpack_from("<HHHHH", old, 54)
    sections = [struct.unpack_from("<IIQQQQIIQQ", old, shoff+i*shent) for i in range(shnum)]
    names = sections[shstr][4]
    entries = {old[names+s[0]:].split(b"\0", 1)[0]: (shoff+i*shent, s) for i, s in enumerate(sections)}
    poolrow, pool = entries[b".dynstr"]
    relrow, rel = entries[b".rela.plt"]
    _, dyn = entries[b".dynamic"]
    assert [sections[s[6]] for s in sections if s[1] in (6, 11)] == [pool, pool]
    assert pool[3:6] == (0x240, 0x240, 31) and rel[3:6] == (0x260, 0x260, 24) and rel[8] == 8
    assert (entries[b".plt"][1][4] == 0x280 and not any(old[0x278:0x280])
            and len(old) == 67496)
    fields = {tag: off+8 for off in range(dyn[4], dyn[4]+dyn[5], 16)
              for tag, in [struct.unpack_from("<Q", old, off)] if tag}
    assert all(struct.unpack_from("<Q", old, fields[tag]) == (value,)
               for tag, value in [(5, pool[3]), (10, 31), (23, rel[3]), (2, 24)])
    data = bytearray(old)
    data[0x268:0x280] = old[0x260:0x278]
    data[0x25f:0x263] = b"box\0"
    for at, value in [(fields[1], 31), (fields[10], 35), (poolrow+32, 35),
                      (fields[23], 0x268), (relrow+16, 0x268), (relrow+24, 0x268)]:
        struct.pack_into("<Q", data, at, value)
    assert data[phoff:phoff+phent*phnum] == old[phoff:phoff+phent*phnum]
    assert data[0x240:0x25f] == old[0x240:0x25f] and len(data) == len(old)
    dest.write_bytes(data)


def check(work):
    root, *_ = fixture(work, "A")
    src = alias_case(root, "old.so")
    dest = root / "within-original-file"
    displace(src, dest)
    old, data = src.read_bytes(), dest.read_bytes()
    assert tags(dest) == ([b"box"], 0x240) and path(dest) == path(src) == [b"$ORIGIN"]
    assert b"35 (bytes)" in run("readelf", "-dW", dest).stdout
    out = root / "new-pool"
    run("objcopy", "--dump-section", f".dynstr={out}", dest, root / "objcopy-out")
    assert out.read_bytes() == old[0x240:0x25f] + b"box\0"
    assert run("readelf", "-rW", dest).stdout.splitlines()[-1] == run("readelf", "-rW", src).stdout.splitlines()[-1]
    assert run("readelf", "--dyn-syms", "-W", dest).stdout == run("readelf", "--dyn-syms", "-W", src).stdout
    assert call_alias(src, "old.so") == (31, 46)
    shutil.copyfile(root / "libnew.so", root / "box")
    assert call_alias(dest, "old.so") == (79, 46)
    call_value, = [int(row.split()[0], 16) for row in run("nm", "-D", src).stdout.splitlines() if row.endswith(b" T call")]
    before, before817 = fixed_reads(src, call_value)
    after, after817 = fixed_reads(dest, call_value)
    assert before != after and before817 == after817 == b"0"
    assert bytes.fromhex(before.decode()) == old[0x260:0x278]
    assert bytes.fromhex(after.decode()) == data[0x260:0x278]
    if "--compare" in sys.argv:
        folder = Path(__file__).resolve().parent
        pathless = root / "pathless.so"
        runpy.run_path(str(folder/"needed-prefix.py"))["without_runpath"](src, pathless)
        for source in (src, pathless):
            displace(source, dest)
            run("lake", "env", "lean", "--run", folder/"EnrolledPool.lean", "--compare",
                source, dest, "libold.so", "box", cwd=THEORY)
            program = "import ctypes,sys; d=ctypes.CDLL(sys.argv[1]); print(d.call(),getattr(d,'old.so')())"
            for image, answer in [(source,b"31 46"),(dest,b"79 46")]:
                assert subprocess.check_output([sys.executable,"-c",program,image],
                    env={"PATH":os.environ["PATH"],"LD_LIBRARY_PATH":str(root)}).strip() == answer
            print("Complete ordinary replacement observations agree:", source.name, path(dest))
        displace(src, dest)
    root.rename(work / "relocated")
    assert call_alias(work / "relocated" / dest.name, "old.so") == (79, 46)
    print("File 67496; pool 31 -> 35; call 31 -> 79; old.so 46; VA 817 0.")
    print("Original RELA address 0x260:", before.decode(), "->", after.decode())


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        check(Path(directory))
