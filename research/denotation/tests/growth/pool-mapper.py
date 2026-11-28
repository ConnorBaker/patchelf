"""Check the declared glibc mapping interval on the same versioned AArch64 package."""
from argparse import ArgumentParser
import ctypes
import _ctypes
import json
import os
from pathlib import Path
import resource
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve()
PACKAGE = runpy.run_path(str(HERE.with_name("pool-binding.py")))
LONG = "$ORIGIN" + ":a" * 2164
SHORT = "$ORIGIN" + ":a" * 1561
PAGE = 4096


def after_close(file):
    """Return the actual file's remaining virtual pages relative to its load bias."""
    lib = ctypes.CDLL(str(file))
    assert (lib.call(), getattr(lib, "old.so")()) == (31, 46)
    info = (ctypes.c_void_p * 4)()
    assert ctypes.CDLL(None).dladdr(ctypes.cast(lib.call, ctypes.c_void_p), ctypes.byref(info))
    bias = info[1]
    _ctypes.dlclose(lib._handle)
    st = file.stat()
    pages = []
    for row in Path("/proc/self/maps").read_text().splitlines():
        span, _, _, device, inode, *_ = row.split()
        if int(inode) != st.st_ino or device != f"{os.major(st.st_dev):02x}:{os.minor(st.st_dev):02x}":
            continue
        lo, hi = (int(x, 16) for x in span.split("-"))
        pages.extend(range((lo-bias)//PAGE, (hi-bias)//PAGE))
    return pages


def observe(file, fails=False):
    args = [sys.executable, "-B", HERE, "observe", file]
    child = subprocess.run(args, env=PACKAGE["ENV"] | {"LD_LIBRARY_PATH": str(file.parent)}, capture_output=True)
    if fails:
        assert child.returncode and b"ELF load command address/offset not page-aligned" in child.stderr
        return
    assert child.returncode == 0, child.stderr
    return set(json.loads(child.stdout))


def fixture(src, name, va, offset, file_size, memory_size, alignment, pad, last=False, flags=4):
    raw = bytearray(src.read_bytes())
    phdr, = struct.unpack_from("<Q", raw, 32)
    stride, = struct.unpack_from("<H", raw, 54)
    assert stride == 56 and struct.unpack_from("<I", raw, phdr+3*stride)[0] == 0x6474e550
    at = phdr + (3 if last else 1)*stride
    if not last:
        raw[at+stride:at+3*stride] = raw[at:at+2*stride]
    struct.pack_into("<II6Q", raw, at, 1, flags, offset, va, va, file_size, memory_size, alignment)
    path = src.parent / name
    path.write_bytes(raw.ljust(pad, b"\x00"))
    return path


def edit(tool, source, name):
    output = source.parent / "result"
    output.write_bytes(b"prior")
    output.chmod(0o755)
    proc = subprocess.run([tool, "--set-rpath", name, "--output", output, source], capture_output=True)
    if proc.returncode:
        assert proc.returncode == 1 and output.read_bytes() == b"prior"
        return None
    stdout = subprocess.check_output([tool, "--print-rpath", output])
    assert stdout == name.encode() + b"\n"
    return output


def check(tool, grouped, booleans, reference, work):
    assert os.sysconf("SC_PAGE_SIZE") == PAGE and os.uname().machine == "aarch64"
    src = PACKAGE["build"](work)
    later = fixture(src, "later.so", 0x21000, 0x1000, 512, 512, PAGE, 0, last=True)
    growing = fixture(src, "outside.so", 0x11000, 0, 0x12000, 0x12000, PAGE, 0x14000)
    same = fixture(src, "unchanged.so", 0x11000, 0, 0x13040, 0x13040, PAGE, 0x13040)
    masked = fixture(src, "masked.so", 0x11000, 0, 0x3a4, 0x11000, PAGE, 0x50000, flags=6)
    assert observe(later) == set()
    assert observe(growing) == set(range(0x21, 0x23))
    assert observe(same) == set(range(0x21, 0x25))
    observe(masked)
    if grouped:
        observe(edit(grouped, masked, LONG), fails=True)
    if booleans:
        assert observe(edit(booleans, growing, LONG)) == set(range(0x21, 0x27))
    for original, name, required in ((src, LONG, False), (later, LONG, True),
            (masked, LONG, False), (growing, LONG, False), (same, SHORT, True)):
        old = observe(original)
        output = edit(tool, original, name)
        if output is not None:
            assert observe(output) <= old
            if original == later and reference:
                for editor in (tool, reference):
                    successor = work / "successor"
                    successor.write_bytes(b"prior")
                    result = subprocess.run([editor, "--replace-needed", "libold.so", "box",
                                             "--output", successor, output], capture_output=True)
                    if result.returncode == 0:
                        PACKAGE["live"](successor, original, 79)
                    else:
                        assert editor == tool and result.returncode == 1 and successor.read_bytes() == b"prior"
                    print(editor.name, "following replacement", result.returncode)
        elif required:
            raise AssertionError(f"lost viable original {original.name}")
        print(original.name, "published" if output is not None else "declined", sorted(old))
    pie = work / "pie"
    subprocess.run(["cc", "-pie", "-fPIE", "-fuse-ld=bfd", "-nostdlib",
        "-Wl,--build-id=none,--hash-style=both,--spare-dynamic-tags=5,-e,_start",
        "-x", "assembler", "-", "-x", "none", "-L"+str(work), "-Wl,--no-as-needed",
        "-lold", "-o", pie], input=b".global _start\n_start:\n bl answer\n mov x8, 93\n svc 0\n", check=True)
    for file in (pie, edit(tool, pie, LONG)):
        assert subprocess.run([file], env=PACKAGE["ENV"] | {"LD_LIBRARY_PATH": str(work)}).returncode == 31


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if sys.argv[1:2] == ["observe"]:
        print(json.dumps(after_close(Path(sys.argv[2]))))
    else:
        parser = ArgumentParser(description=__doc__)
        parser.add_argument("tool", type=Path)
        parser.add_argument("--grouped", type=Path)
        parser.add_argument("--booleans", type=Path)
        parser.add_argument("--reference", type=Path)
        args = parser.parse_args()
        with TemporaryDirectory(prefix="elf-glibc-map-") as tmp:
            check(args.tool.resolve(), args.grouped and args.grouped.resolve(),
                  args.booleans and args.booleans.resolve(), args.reference and args.reference.resolve(), Path(tmp))
