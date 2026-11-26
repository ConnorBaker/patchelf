"""Two resident SONAME spellings on one linked DSO with an observed operand byte."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from needed_wire import ENV, NEW, OLD, fixture
from replacement_command import COMMAND
from soname import views
from table_extent import READERS

EARLIER, ORIGINAL = b"libearlier.so", b"libali.so"


def observe(tool, file, last, watched):
    assert views(file) == ([EARLIER, last],) * 3
    assert subprocess.check_output([tool, "--print-soname", file], env=ENV) == last + b"\n"
    # Open the DSO by its private pathname. Only the selected alias should find that handle.
    child = """import ctypes as c, sys
lib = c.CDLL(sys.argv[1])
print(lib.call(), c.c_ubyte.in_dll(lib, 'watched').value)
for name in sys.argv[2:]:
    try: same = c.CDLL(name)._handle == lib._handle
    except OSError: same = False
    print(int(same))
"""
    aliases = [EARLIER, ORIGINAL, NEW]
    result = subprocess.check_output([sys.executable, "-c", child, file, *aliases], env=ENV)
    assert list(map(int, result.split())) == [31, watched, *(n == last for n in aliases)]


def check(work, tool, require_success):
    root, linked, _, pool, old, first, later = fixture(work, "A")
    assert first % 256 != old % 256 == later % 256
    data = bytearray(linked.read_bytes())
    _, sections = READERS["rows"](data)
    dyn_index, dyn = next((k, s) for k, (_, s) in enumerate(sections) if s[1] == 6)
    origin = data.index(pool)
    data[origin+old:origin+old+len(OLD)] = ORIGINAL
    earlier = later + len(NEW) + 12
    assert data[origin+earlier:origin+earlier+len(EARLIER)+1] == bytes(len(EARLIER)+1)
    data[origin+earlier:origin+earlier+len(EARLIER)] = EARLIER
    struct.pack_into("<QQ", data, dyn[4], 14, earlier)
    stop = next(i for i in range(dyn[4], dyn[4]+dyn[5], 16) if data[i:i+8] == bytes(8))
    assert data[stop:stop+32] == bytes(32)
    struct.pack_into("<QQ", data, stop, 14, old)
    operand = stop + 8
    symbols = []
    for _, sym in sections:
        if sym[1] not in (2, 11):
            continue
        strings = sections[sym[6]][1][4]
        for at in range(sym[4], sym[4]+sym[5], 24):
            idx, = struct.unpack_from("<I", data, at)
            if READERS["spelling"](data, strings+idx) == b"watched":
                assert data[at+4] == 0x12
                data[at+4] = 0x11  # STB_GLOBAL, STT_OBJECT
                struct.pack_into("<HQQ", data, at+6, dyn_index, dyn[3]+operand-dyn[4], 1)
                symbols.append(at)
    assert len(symbols) == 2
    src, out = root/"private.bin", root/"published.bin"
    src.write_bytes(data)
    observe(tool, src, ORIGINAL, old % 256)
    for i in (first, later):
        encoded = bytearray(data)
        struct.pack_into("<Q", encoded, operand, i)
        out.write_bytes(encoded)
        observe(tool, out, NEW, i % 256)
    # The neighbor subscribes to the next byte, which the first index preserves.
    neighbor = bytearray(data)
    for at in symbols:
        struct.pack_into("<Q", neighbor, at+8, dyn[3]+operand-dyn[4]+1)
    control = root/"neighbor.bin"
    control.write_bytes(neighbor)
    subprocess.run([tool, "--set-soname", NEW, "--output", out, control], env=ENV, check=True)
    observe(tool, out, NEW, (old >> 8) % 256)
    out.write_bytes(b"previous destination")
    result = subprocess.run([tool, "--set-soname", NEW, "--output", out, src], env=ENV, capture_output=True)
    assert src.read_bytes() == data
    if result.returncode == 0:
        observe(tool, out, NEW, old % 256)
    else:
        assert result.returncode == 1 and out.read_bytes() == b"previous destination", result.stderr
        assert not require_success, result.stderr
    print(f"source index {old}, choices {first} and {later}, ordinary exit {result.returncode}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tool", default=COMMAND, type=Path)
    parser.add_argument("--require-success", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        check(Path(tmp), args.tool.resolve(), args.require_success)
