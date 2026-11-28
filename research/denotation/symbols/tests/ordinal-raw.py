"""Ordinary symbol-map controls, optionally with an already grown official input."""
import ctypes
from pathlib import Path
import runpy
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parents[2]
lookup = runpy.run_path(str(RESEARCH / "compact-editor/rename-lookup/unchanged-index/replay.py"))
fields = runpy.run_path(str(HERE / "held-relocation-rows.py"))["fields"]


def rename(executable, source, mapping, output, allowed):
    output.write_bytes(b"SENTINEL")
    call = subprocess.run([executable, "--rename-dynamic-symbols", mapping, "--output", output, source],
                          capture_output=True)
    assert (call.returncode == 0) == allowed, (source, call.stderr)
    if not allowed:
        assert output.read_bytes() == b"SENTINEL"


def versions(executable, directory):
    package = directory / "gnu"
    lookup["build"](package, "gnu")
    original = package / lookup["LIB"]
    (symbols, index), (strings, spelling), records, _ = lookup["raw_symbol"](original)
    mapping = directory / "map"
    mapping.write_text("vAb vBA\n")
    for key, grants in [("low", [(symbols, index, 1)]), ("high", [(symbols, index + 3, 1)]),
                        ("spelling", [(strings, spelling, 4)]),
                        ("both", [(symbols, index, 1), (strings, spelling, 4)])]:
        data = bytearray(original.read_bytes())
        for pos, (section, address, length) in zip(records, grants):
            struct.pack_into("<BBHQQ", data, pos + 4, 1, 0, section, address, length)
        source, out = directory / key, directory / (key + ".so")
        source.write_bytes(data)
        rename(executable, source, mapping, out, key != "both")
        if key != "both":
            answers = lookup["native_lookup"](out, "vBA", index, spelling)
            assert answers[:3] == (22, 11, 22)
            if key in ("low", "spelling"):
                assert answers[3:] == {"low": (344, b"vBA\0"), "spelling": (360, b"vAb\0")}[key]
    separate = directory / "distinct"
    lookup["build"](separate, "gnu", "vBA")
    rename(executable, separate / lookup["LIB"], mapping, directory / "merge.so", False)


def live_byte(source, address):
    library = ctypes.CDLL(str(source.resolve()))
    linkmap = ctypes.c_void_p()
    assert ctypes.CDLL(None).dlinfo(ctypes.c_void_p(library._handle), 2, ctypes.byref(linkmap)) == 0
    return ctypes.c_ubyte.from_address(ctypes.c_size_t.from_address(linkmap.value).value + address).value


def after_set(executable, directory, provider, mapping):
    staged = directory / "path.so"
    subprocess.run([executable, "--set-rpath", "changed_rpath", "--output", staged, provider], check=True)
    source = staged.read_bytes()
    start, = struct.unpack_from("<Q", source, 32)
    count, = struct.unpack_from("<H", source, 56)
    load = next(p for p in range(start, start + count * 56, 56)
                if struct.unpack_from("<II", source, p) == (1, 5))
    offset, address = struct.unpack_from("<QQ", source, load + 8)
    static = fields(source)[2]
    record = next(p for p in range(static[4], static[4] + static[5], 24) if source[p + 4] == 4)
    for distance in (0, 3):
        pos = load + 32 + distance
        va = address + pos - offset
        data = bytearray(source)
        struct.pack_into("<BBHQQ", data, record + 4, 1, 0, 0xfff1, va, 1)
        original, output = directory / f"held-{distance}.so", directory / f"renamed-{distance}.so"
        original.write_bytes(data)
        assert live_byte(original, va) == source[pos]
        rename(executable, original, mapping, output, distance == 3)
        if distance == 3:
            assert live_byte(output, va) == source[pos] == 0


if __name__ == "__main__":
    executable = Path(sys.argv[1]).resolve()
    with TemporaryDirectory() as work:
        versions(executable, Path(work))
        if len(sys.argv) > 2:
            after_set(executable, Path(work), *map(Path, sys.argv[2:]))
