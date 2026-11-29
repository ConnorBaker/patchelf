"""Run with a Lean editor and upstream patchelf on a native GNU/Linux host."""
import ctypes as C
import os
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

from needed_wire import run


class DlPhdrInfo(C.Structure):
    _fields_ = [("base", C.c_size_t), ("name", C.c_char_p),
                ("phdr", C.c_void_p), ("count", C.c_ushort)]


def live(path):
    library = C.CDLL(str(path))
    found = []

    @C.CFUNCTYPE(C.c_int, C.POINTER(DlPhdrInfo), C.c_size_t, C.c_void_p)
    def find(obj, _size, _data):
        info = obj.contents
        if info.name != os.fsencode(path):
            return 0
        found.append((info.base, info.phdr, info.count))
        return 1

    assert C.CDLL(None).dl_iterate_phdr(find, None) == 1
    base, phdr, count = found[0]
    wide = C.sizeof(C.c_void_p) == 8
    header = struct.Struct("=II6Q" if wide else "=8I")
    build_ids, caches = [], []
    for i in range(count):
        row = header.unpack(C.string_at(phdr + i * header.size, header.size))
        if row[0] != 4:  # PT_NOTE
            continue
        va, size = (row[3], row[6]) if wide else (row[2], row[5])
        alignment = max(4, row[7])
        raw = C.string_at(base + va, size)
        off = 0
        while off + 12 <= size:
            namesz, descsz, kind = struct.unpack_from("=III", raw, off)
            name = raw[off + 12 : off + 12 + namesz]
            start = (off + 12 + namesz + alignment - 1) // alignment * alignment
            if start + descsz > size:
                break
            desc = raw[start : start + descsz]
            if (name, kind) == (b"GNU\0", 3):
                build_ids.append(desc.hex())
            if (name, kind) == (b"NixOS\0", 0x63A86CB6):
                caches.append(desc.hex())
            off = (start + descsz + alignment - 1) // alignment * alignment
    print(library.call(), ",".join(build_ids) or "-", ",".join(caches) or "-")


def check(producer, upstream, root):
    def compile_lib(path, source, *args):
        run(os.environ.get("CC", "cc"), "-shared", "-nostdlib", "-fPIC",
            "-Wl,--build-id=sha1", "-x", "c", "-", *args, "-o", path, input=source, text=True)

    for directory, value in (("a", 31), ("b", 79)):
        (root / directory).mkdir()
        compile_lib(root / directory / "libanswer.so", f"int answer(void) {{ return {value}; }}",
                    "-Wl,-soname,libanswer.so")
    package = root / "libclient.so"
    compile_lib(package, "extern int answer(void); int call(void) { return answer(); }",
                "-L" + str(root / "a"), "-lanswer")

    def observe():
        return run(sys.executable, "-B", __file__, "--live", package, text=True).stdout.split()

    run(upstream, "--set-rpath", "$ORIGIN/a", package)
    value, build_id, cache = observe()
    assert value == "31" and len(bytes.fromhex(build_id)) == 20 and cache == "-"
    for tool, flags, answer, directory in [
        (producer, ["--build-resolution-cache"], "31", "a"),
        (upstream, ["--set-rpath", "$ORIGIN/b"], "79", None),
        (upstream, ["--build-resolution-cache"], "79", "b"),
    ]:
        run(tool, *flags, package)
        value, seen_id, cache = observe()
        expected = (b"libanswer.so\0?$ORIGIN/" + directory.encode() + b"\0\0").hex() if directory else "-"
        assert (value, cache) == (answer, expected), (flags, value, cache)
        assert seen_id == build_id, f"{tool} {flags}: loaded GNU build ID {seen_id}, expected {build_id}"


if __name__ == "__main__":
    if sys.argv[1] == "--live":
        live(Path(sys.argv[2]))
    else:
        with TemporaryDirectory(prefix="patchelf-cache-build-id-") as work:
            check(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(work))
