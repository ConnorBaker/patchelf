"""Observe ld.so's registered name on the official AArch64 PIE's last partial file page."""
import argparse
import hashlib
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory


REQUEST = runpy.run_path(str(Path(__file__).with_name("interpreter-zero-edge.py")))["REQUEST"]
ORIGINAL = "c3f9ea25c220656aeaba12eacda4b49349a244b1ef6ab1a3ea2676d313b20963"
GDB = """
set pagination off
set debuginfod enabled off
set disable-randomization off
start
python
import gdb, struct
inf = gdb.selected_inferior()
read = lambda a, n: bytes(inf.read_memory(a, n))
aux = dict(struct.iter_unpack('<QQ', open('/proc/%d/auxv' % inf.pid, 'rb').read()))
ph = [struct.unpack('<II6Q', read(aux[3]+i*aux[4], 56)) for i in range(aux[5])]
bias = aux[3] - next(p[3] for p in ph if p[0] == 6)
dyn = next(p for p in ph if p[0] == 2)
debug = next(v for t,v in struct.iter_unpack('<QQ', read(bias+dyn[3], dyn[5])) if t == 21)
m = int.from_bytes(read(debug+8,8), 'little')
while m:
    a,p,_,nxt = struct.unpack('<4Q',read(m,32))
    if a == aux[7]:
        name = read(p,64).split(bytes(1))[0]
        found = [int(gdb.parse_and_eval('(unsigned long)(void*)dlopen("%s",6)' % s)) == m for s in ('Z','puts')]
        print('REGISTRATION', name.hex() or '-', int(found[0]), int(found[1]))
        break
    m = nxt
end
"""


def original(data, delta, whole_page=False, bss_flags=None):
    assert hashlib.sha256(data).hexdigest() == ORIGINAL
    start, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    slots = {struct.unpack_from("<I", data, i)[0]: i for i in range(start, start+stride*count, stride)}
    pos, va = 0x30200, 0x80200
    b = bytearray(data)
    b.extend(bytes(pos-len(b)) + (b"Z" if bss_flags is None else b"\0Z\0"))
    size = 0x1001 if whole_page else 1
    flags, memsz = (4, size) if bss_flags is None else (bss_flags, 2)
    struct.pack_into("<II6Q", b, slots[0x6474E550], 1, flags, pos, va, va, size, memsz, 65536)
    struct.pack_into("<Q", b, slots[3]+16, 0x81000 if whole_page else va+1+delta)
    return b


def observe(path, script, expected):
    path.chmod(0o755)
    assert subprocess.check_output([path]) == b"Hello world\n"
    run = subprocess.check_output(["gdb", "-nx", "-q", "-batch", "-x", script, path], stderr=subprocess.STDOUT)
    registration, = [line for line in run.splitlines() if line.startswith(b"REGISTRATION ")]
    assert registration.split()[1:] == {
        b"Z": [b"5a", b"1", b"0"], b"": [b"-", b"0", b"0"], b"puts": [b"70757473", b"0", b"1"]
    }[expected], registration


def program_rows(data):
    start, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    return [(at, struct.unpack_from("<II6Q", data, at))
            for at in range(start, start+count*stride, stride)]


def page_worlds(data, tool, work, refuses_shadow):
    """Keep the native registration and the result of the read at each page size."""
    src, out, script = work/"input", work/"output", work/"read.gdb"
    seed = original(data, -1)
    slot, = [at for at, row in program_rows(seed) if row[0] == 0x6474e551]

    def readings(image):
        rows = [r for _, r in program_rows(image)]
        address, = [r[3] for r in rows if r[0] == 3]
        assert address == 0x80200
        loads = [r for r in rows if r[0] == 1 and r[6]]
        result = []
        for page in (4096, 8192, 16384, 32768, 65536):
            assert all((r[2]-r[3]) % page == 0 for r in loads)
            owner = next(r for r in reversed(loads) if r[3]//page <= address//page <= (r[3]+r[6]-1)//page)
            assert owner[5] == owner[6] == 1
            off = owner[2]//page*page + address - owner[3]//page*page
            assert image[off:off+2] == b"Z\0"
            result.append(b"Z" if owner[1] & 4 else None)
        return result

    for distance in (0x4000, 0x10000):
        for flags in (0, 4):
            image = bytearray(seed)
            pos, va = 0x30200+distance, 0x80200+distance
            image.extend(bytes(pos+1-len(image)))
            struct.pack_into("<II6Q", image, slot, 1, flags, pos, va, va, 1, 1, 65536)
            expected = [b"Z"]*5
            shadow = distance == 0x4000 and flags == 0
            if shadow:
                expected[3:] = [None, None]
            assert readings(image) == expected
            src.write_bytes(image)
            observe(src, script, b"Z")
            out.write_bytes(b"sentinel")
            run = subprocess.run([tool, "--print-rpath", "--set-rpath", REQUEST, "--output", out, src],
                                 capture_output=True)
            assert run.stdout == b"\n"
            if refuses_shadow and shadow:
                assert run.returncode == 1 and out.read_bytes() == b"sentinel"
            else:
                assert run.returncode == 0, run.stderr
                assert subprocess.check_output([tool, "--print-rpath", out]) == REQUEST+b"\n"
                assert readings(out.read_bytes()) == expected
                observe(out, script, b"Z")
            print(f"Second LOAD {va:#x}, flags {flags}, page readings {expected}, status {run.returncode}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("official", type=Path)
    parser.add_argument("tool", type=Path)
    parser.add_argument("--partial-bss", action="store_true", help="compare a nonzero partial BSS byte on read-only and writable mappings")
    parser.add_argument("--page-worlds", action="store_true", help="compare a readable native name with a shadow on larger pages")
    parser.add_argument("--policy", choices=["selected", "refuses", "retains", "realizes"], default="selected")
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    data, tool = args.official.read_bytes(), args.tool.resolve()
    assert os.sysconf("SC_PAGE_SIZE") == 4096
    with TemporaryDirectory(prefix="elf-interpreter-eof-") as tmp:
        work = Path(tmp)
        script, src, out = work/"read.gdb", work/"input", work/"output"
        script.write_text(GDB)
        if args.page_worlds:
            page_worlds(data, tool, work, args.policy == "refuses")
            raise SystemExit(0)
        if args.partial_bss:
            for delta in (-1, 0, 1):
                for flags in (4, 6):
                    src.write_bytes(original(data, delta, bss_flags=flags))
                    expected = b"Z" if delta == 0 and flags == 4 else b""
                    observe(src, script, expected)
                    assert subprocess.check_output([tool, "--print-rpath", "--set-rpath", REQUEST, "--output", out, src]) == b"\n"
                    assert subprocess.check_output([tool, "--print-rpath", out]) == REQUEST+b"\n"
                    observe(out, script, expected)
                    print(f"VA {0x80201+delta:#x}, flags {flags}, registration {expected!r}")
            raise SystemExit(0)
        for delta, before, emitted in [(-1,b"Z",b"Z"), (0,b"",b""), (1,b"",b"puts")]:
            src.write_bytes(original(data, delta))
            observe(src, script, before)
            out.write_bytes(b"sentinel")
            run = subprocess.run([tool, "--print-rpath", "--set-rpath", REQUEST, "--output", out, src], capture_output=True)
            assert run.stdout == b"\n"
            if run.returncode:
                assert run.returncode == 1 and out.read_bytes() == b"sentinel"
                assert args.policy == "refuses" or (args.policy == "retains" and delta == 1)
            else:
                assert args.policy != "refuses" and subprocess.check_output([tool, "--print-rpath", out]) == REQUEST+b"\n"
                observe(out, script, emitted if args.policy == "selected" else before)
            if args.policy == "selected":
                # A distinct representation makes the first two physical bytes beyond the old EOF zero.
                # This prepares a candidate from the source; the ordinary invocation above received the original.
                src.write_bytes(original(data, delta)+b"\0")
                observe(src, script, before)
                assert subprocess.check_output([tool, "--set-rpath", REQUEST, "--output", out, src]) == b""
                assert out.stat().st_size == 201966 and out.read_bytes()[0x30201:0x30208] == b"\0\0puts\0"
                assert subprocess.check_output([tool, "--print-rpath", out]) == REQUEST+b"\n"
                observe(out, script, before)
            print(f"VA {0x80201+delta:#x}, status {run.returncode}")
        # Deliberately declare a full page beyond EOF to distinguish missing backing from partial-page zero.
        src.write_bytes(original(data, 0, whole_page=True))
        assert subprocess.run([src], capture_output=True).returncode == -7
