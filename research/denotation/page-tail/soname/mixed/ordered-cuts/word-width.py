"""Compare one- and eight-byte exports over the old DT_STRSZ value on AArch64 Linux."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def table(image):
    shoff, = struct.unpack_from("<Q", image, 40)
    stride, count = struct.unpack_from("<HH", image, 58)
    sections = [struct.unpack_from("<II4QII2Q", image, shoff + i * stride) for i in range(count)]
    index, = [i for i, section in enumerate(sections) if section[1] == 6]
    dynamic = sections[index]
    rows = []
    for pos in range(dynamic[4], dynamic[4] + dynamic[5], 16):
        tag, value = struct.unpack_from("<2Q", image, pos)
        if tag == 0:
            break
        rows.append((tag, value))
    symbols, = [section for section in sections if section[1] == 11]
    names = sections[symbols[6]][4]
    symbol, = [i for i in range(symbols[4], symbols[4] + symbols[5], symbols[9])
               if image.startswith(b"_start\0", names + struct.unpack_from("<I", image, i)[0])]
    return rows, index, dynamic, symbol


def objects(file):
    # A fresh process prevents dlopen from reusing the previous image.
    script = ("import ctypes,sys; lib=ctypes.CDLL(sys.argv[1]); "
              "print(ctypes.c_uint64.in_dll(lib,'_start').value,"
              "ctypes.c_ubyte.in_dll(lib,'sampled').value)")
    return tuple(map(int, subprocess.check_output([sys.executable, "-IS", "-c", script, file]).split()))


def compare(work, editor, fixture):
    records = []
    request = "x" * 255
    for size in (44, 255, 256, 257):
        data, _ = fixture.build(work, "/original/long", "s" * (size - 32))
        rows, index, dyn, symbol = table(data)
        size_row = rows.index((10, size))
        for width in (1, 8):
            image = bytearray(data)
            image[symbol + 4] = 17
            struct.pack_into("<HQQ", image, symbol + 6, index, dyn[3] + 16 * size_row + 8, width)
            src, out = work/"source", work/"result"
            src.write_bytes(image)
            src.chmod(0o751)
            assert objects(src) == (size, 0)
            subprocess.run([editor, "--set-rpath", request, "--output", out, src], check=True)
            subprocess.run([editor, "validate", out], check=True, capture_output=True)
            assert subprocess.check_output([editor, "--print-rpath", out]).rstrip(b"\n") == request.encode()
            assert src.read_bytes() == image and subprocess.run([out], timeout=10).returncode == 53
            actual = out.read_bytes()
            rows = table(actual)[0]
            path_pos = rows.index((29, size))
            size_pos = rows.index((10, size + 256))
            word, bss = objects(out)
            assert (path_pos, size_pos, word, bss) == ((2, 7, size+256, 0) if width == 1 else (7, 6, size, 0))
            records.append(dict(pool=size, width=width, pathRow=path_pos, sizeRow=size_pos,
                                word=word, output=hashlib.sha256(actual).hexdigest(),
                                original=hashlib.sha256(image).hexdigest()))
    return records


def equal_neighbor(work, editor, fixture):
    data, _ = fixture.build(work, "p", "nameX")
    rows, index, dynamic, symbol = table(data)
    old_row = rows.index((10, 24))
    src, out = work/"source", work/"result"
    image = bytearray(data)
    image[symbol + 4] = 17
    struct.pack_into("<HQQ", image, symbol + 6, index, dynamic[3] + 16 * old_row + 8, 8)
    src.write_bytes(image)
    src.chmod(0o751)
    assert objects(src) == (24, 0)
    request = "/root/longer/relocated/path"
    subprocess.run([editor, "--set-rpath", request, "--output", out, src], check=True)
    selected = out.read_bytes()
    rows, _, dynamic, _ = table(selected)
    path_index = rows.index((29, 24))
    keep = rows[:path_index] + rows[path_index+1:]
    words = []
    for i in range(len(rows)):
        candidate = bytearray(selected)
        reordered = keep[:i] + [rows[path_index]] + keep[i:]
        encoded = b"".join(struct.pack("<QQ", *row) for row in reordered)
        offset = dynamic[4]
        candidate[offset:offset+len(encoded)] = encoded
        out.write_bytes(candidate)
        subprocess.run([editor, "validate", out], check=True, capture_output=True)
        assert subprocess.run([out], timeout=10).returncode == 53
        word, bss = objects(out)
        assert bss == 0
        words.append(word)
    assert path_index == 7 and words == [52]*7 + [24, 24]
    return dict(input=hashlib.sha256(image).hexdigest(), selected=hashlib.sha256(selected).hexdigest(),
                selectedCut=path_index, wordsByCut=words)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    args = parser.parse_args()
    repo = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
    with tempfile.TemporaryDirectory(prefix="patchelf-pool-width-") as folder:
        work = Path(folder)
        for name in ("grow.py", "probe.s", "dynamic.ld"):
            (work/name).write_bytes(subprocess.check_output(
                ["git", "-C", repo, "show", f"7a53c7472:lean/tests/fixtures/page-tail/{name}"]))
        spec = importlib.util.spec_from_file_location("fixture", work/"grow.py")
        fixture = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(fixture)
        editor = args.editor.resolve()
        print(json.dumps({"widthPairs": compare(work, editor, fixture),
                          "equalNeighbor": equal_neighbor(work, editor, fixture)}, indent=2))
