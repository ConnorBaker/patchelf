"""Replay the relocation-target distinction using two ordinary executables."""
import argparse
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("reference", type=Path)
parser.add_argument("candidate", type=Path)
parser.add_argument("cached", type=Path)
parser.add_argument("--clear-empty-target", action="store_true",
                    help="expect the candidate to clear empty relocation targets")
args = parser.parse_args()
original = args.cached.read_bytes()
assert hashlib.sha256(original).hexdigest() == "e1cba0cb730904a9c39a7bdb79a4fff0b8d008de31a9b19efa5045a7465e5382"
assert original[4:6] == bytes((1, 1))


def sections(data):
    offset, = struct.unpack_from("<I", data, 32)
    width, count, names = struct.unpack_from("<HHH", data, 46)
    assert width == 40
    rows = [struct.unpack_from("<10I", data, offset + width*j) for j in range(count)]
    strings = rows[names][4]
    return {data[strings+r[0]:].split(b"\0", 1)[0]: (j, offset+width*j, r)
            for j, r in enumerate(rows)}


names = sections(original)
cache, _, _ = names[b".note.nixos.ldcache"]
_, where, section = names[b".mdebug.abi32"]
symbols, _, _ = names[b".dynsym"]
assert section[1:3] == (1, 0) and section[5] == 0
sentinel = b"preserve this destination"
with tempfile.TemporaryDirectory() as scratch:
    src, dst = (Path(scratch) / name for name in ("package", "delivered"))
    for kind, entsize in ((4, 12), (9, 8), (1, 0)):
        data = bytearray(original)
        for index, value in [(1, kind), (6, symbols if kind != 1 else 0),
                             (7, cache), (9, entsize)]:
            struct.pack_into("<I", data, where + index*4, value)
        src.write_bytes(data)
        for editor in ("reference", "candidate"):
            for dependency in ("libfoo.so", "absent"):
                dst.write_bytes(sentinel)
                result = subprocess.run([getattr(args, editor).resolve(), "--remove-needed",
                                         dependency, "--output", dst, src], capture_output=True)
                out = dst.read_bytes()
                assert src.read_bytes() == data
                refused = (editor == "candidate" and not args.clear_empty_target and
                           kind in (4, 9) and dependency == "libfoo.so")
                assert (result.returncode != 0) == refused
                if refused:
                    assert out == sentinel and b"dedicated licensed record" in result.stderr
                else:
                    found = sections(out)
                    assert (b".note.nixos.ldcache" in found) == (dependency == "absent")
                    assert (out == data) == (dependency == "absent")
                    _, _, retained = found[b".mdebug.abi32"]
                    assert retained[7] == (0 if kind in (4, 9) and dependency == "libfoo.so" else cache)
                print(json.dumps(dict(editor=editor, kind=kind, operand=dependency,
                                      rc=result.returncode, output=hashlib.sha256(out).hexdigest())))
