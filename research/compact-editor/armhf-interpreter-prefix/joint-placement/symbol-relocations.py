"""Static-relocation inputs to an interpreter edit on the official i386 and AMD64 files."""
import argparse
import re
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def table(source):
    data = source.read_bytes()
    width = 4 if data[4] == 1 else 8
    endian = "<" if data[5] == 1 else ">"
    header = struct.unpack_from(endian + ("HHIIIIIHHHHHH" if width == 4 else "HHIQQQIHHHHHH"), data, 16)
    offset, stride, count, names = header[5], *header[10:13]
    format_ = endian + ("10I" if width == 4 else "IIQQQQIIQQ")
    entries = [struct.unpack_from(format_, data, offset + i * stride) for i in range(count)]
    strings = entries[names]
    pool = data[strings[4]:strings[4] + strings[5]]
    named = {pool[row[0]:pool.index(0, row[0])].decode(): (i, row) for i, row in enumerate(entries)}
    return data, width, endian, offset, stride, format_, named


def static_symbol(data, width, endian, named, owner):
    _, symbols = named[".symtab"]
    owner_index = named[owner][0]
    for i in range(symbols[5] // symbols[9]):
        entry = symbols[4] + i * symbols[9]
        info = data[entry + (12 if width == 4 else 4)]
        shndx = struct.unpack_from(endian + "H", data, entry + (14 if width == 4 else 6))[0]
        if info == 3 and shndx == owner_index:
            return i, entry + (4 if width == 4 else 8)
    raise ValueError(owner)


def relocated(source, written, *, rela, target, kind, owner=None, displacement=0, addend=7):
    data, width, endian, offset, stride, format_, named = table(source)
    debug_index, debug = named[".debug_ranges"]
    target_index, target_row = named[target]
    sym_index, _ = named[".symtab"]
    symbol = 0 if owner is None else static_symbol(data, width, endian, named, owner)[0]
    code = "I" if width == 4 else "Q"
    info = (symbol << (8 if width == 4 else 32)) + kind
    record = struct.pack(endian + code * 2, target_row[3] + displacement, info)
    if rela:
        record += struct.pack(endian + ("i" if width == 4 else "q"), addend)
    buffer = bytearray(data)
    padding = (-len(buffer)) % width
    buffer += bytes(padding)
    row = (debug[0], 4 if rela else 9, 0x40, 0, len(buffer), len(record), sym_index, target_index, width, len(record))
    struct.pack_into(format_, buffer, offset + debug_index * stride, *row)
    written.write_bytes(buffer + record)
    printed = subprocess.check_output(["readelf", "-rW", written], text=True)
    return printed.splitlines()[-1].strip()


def verify(editor, source, out, request, should_succeed, displacement=0, extra=()):
    result = subprocess.run([editor, "--page-size", "4096", *extra, "--set-interpreter", request,
                             "--output", out, source], capture_output=True)
    assert (result.returncode == 0) == should_succeed, (source.name, request, result.stderr)
    if should_succeed:
        assert subprocess.check_output([editor, "--print-interpreter", out]).rstrip() == request.encode()
        _, _, _, _, _, _, named = table(out)
        index, interp = named[".interp"]
        symbols = subprocess.check_output(["readelf", "-sW", out], text=True)
        pattern = rf"^\s*\d+:\s+([a-f0-9]+)\s+\d+\s+SECTION\s+LOCAL\s+\S+\s+{index}\s+\.interp\s*$"
        assert [int(value, 16) for value in re.findall(pattern, symbols, re.M)] == [interp[3] + displacement]
    return result.returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    parser.add_argument("fixtures", type=Path, help="tests/no-rpath-prebuild")
    args = parser.parse_args()
    long_path = "/lib/ld-linux-aarch64.so.1"
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        for arch, kind in [("i386", 1), ("amd64", 10)]:
            original = args.fixtures / ("no-rpath-" + arch)
            rela = arch == "amd64"
            for name, typ, delta, request, success in [
                ("none", 0, 0, "/ld", True),
                ("prefix", kind, 0, "/lib/X", True),
                ("changed", kind, 0, "/bad/X", rela),
                ("clipped", kind, 4, "/lib/X", False),
            ]:
                source = d / (name + "-" + arch)
                reading = relocated(original, source, rela=rela, target=".interp", kind=typ, displacement=delta)
                rc = verify(args.editor, source, d / "out", request, success)
                print(arch, name, reading, "exit", rc)
            # The official AMD64 .note.ABI-tag begins immediately after .interp.
            # Its ordinary shorter SET leaves a byte of padding for same-address growth.
            seed = original
            if rela:
                seed = d / "amd64-shorter"
                verify(args.editor, original, seed, long_path, True)
            _, _, _, _, _, _, sections = table(seed)
            interp = sections[".interp"][1]
            for growth in [0, 1]:
                length = interp[5] - 1 + growth
                for name, typ, prefix, ok in [("kept", kind, "/lib", True),
                                              ("changed", kind, "/bad", rela),
                                              ("inert", 0, "/bad", True)]:
                    source = d / f"{arch}-{growth}-{name}"
                    relocated(seed, source, rela=rela, target=".interp", kind=typ)
                    request = prefix + "x" * (length - len(prefix))
                    out = d / "out"
                    verify(args.editor, source, out, request, ok)
                    if ok:
                        new = table(out)[-1][".interp"][1]
                        assert new[3:5] == interp[3:5] and new[5] == length + 1
                    print(arch, "growth", growth, name, "admitted", ok)
        original = args.fixtures / "no-rpath-i386"
        for name, target, owner, request, ok in [
            ("user", ".debug_info", ".interp", long_path, False),
            ("same-base", ".debug_info", ".interp", "/ld", True),
            ("neighbor", ".debug_info", ".note.ABI-tag", long_path, True),
            ("targets-moving", ".interp", ".note.ABI-tag", long_path, False),
        ]:
            source = d / name
            reading = relocated(original, source, rela=False, target=target, kind=1, owner=owner)
            rc = verify(args.editor, source, d / "out", request, ok)
            print("i386", name, reading, "exit", rc)

        raw, width, endian, _, _, _, named = table(original)
        _, field = static_symbol(raw, width, endian, named, ".interp")
        interp = named[".interp"][1]
        for displacement, request, ok in [(1, "/ld", True), (10, "/ld", False), (10, long_path, True)]:
            given = bytearray(raw)
            struct.pack_into(endian + "I", given, field, interp[3] + displacement)
            source = d / f"interior-{displacement}"
            source.write_bytes(given)
            verify(args.editor, source, d / "out", request, ok, displacement)
            print("i386", "section-relative offset", displacement, request, "admitted", ok)
        output = d / "old-storage"
        verify(args.editor, original, output, long_path, True, extra=("--no-clobber-old-sections",))
        pos, size = interp[4:6]
        assert raw[pos:pos + size] == output.read_bytes()[pos:pos + size]
        print("i386 former interpreter bytes retained")


if __name__ == "__main__":
    main()
