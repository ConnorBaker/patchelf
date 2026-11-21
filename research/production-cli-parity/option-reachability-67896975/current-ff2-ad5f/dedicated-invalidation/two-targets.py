"""Relocate two independently named section targets in a single ordinary edit."""
import argparse
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("cache", "editor", "upstream"):
    parser.add_argument(arg, type=Path)
args = parser.parse_args()
base = args.cache.read_bytes()
assert base[4:6] == bytes((1, 1))


def rows(b):
    offset, = struct.unpack_from("<I", b, 32)
    size, count, names = struct.unpack_from("<HHH", b, 46)
    table = [struct.unpack_from("<10I", b, offset+i*size) for i in range(count)]
    text = table[names][4]
    return {b[text+r[0]:].split(b"\0", 1)[0]: (i, offset+i*size, r)
            for i, r in enumerate(table)}


src = rows(base)
cache = src[b".note.nixos.ldcache"][0]
sym = src[b".dynsym"][0]
edges = [(b".mdebug.abi32", 9, 8), (b".comment", 4, 12)]
with tempfile.TemporaryDirectory() as tmp:
    inp, dst = [Path(tmp)/f for f in ("in","out")]
    for second_has_entry in (False, True):
        buf = bytearray(base)
        for index, (name,kind,stride) in enumerate(edges):
            _, addr, original = src[name]
            length = stride if index == 1 and second_has_entry else 0
            if length:
                buf[original[4]:original[4]+length] = bytes(length)
            for col, value in ((1,kind),(2,0),(5,length),(6,sym),(7,cache),(9,stride)):
                struct.pack_into("<I", buf, addr+col*4, value)
        inp.write_bytes(buf)
        before = rows(bytes(buf))
        for label, program in (("upstream",args.upstream),("candidate",args.editor)):
            for operand in ("missing", "libfoo.so"):
                dst.write_bytes(b"sentinel")
                run = subprocess.run([program,"--remove-needed",operand,"--output",dst,inp],capture_output=True)
                kept = operand == "missing"
                refuse = label == "candidate" and second_has_entry and not kept
                assert (run.returncode != 0) == refuse and inp.read_bytes() == buf
                if refuse:
                    assert dst.read_bytes() == b"sentinel"
                    result = "preserved destination"
                else:
                    out = dst.read_bytes()
                    after = rows(out)
                    assert (out == buf) == kept
                    for name, _, _ in edges:
                        i, _, a = before[name]
                        j, _, b = after[name]
                        assert b[7] == (cache if kept else 0)
                        if label == "candidate":
                            assert i == j and a[:7]+a[8:] == b[:7]+b[8:]
                    result = "identity" if kept else "both targets cleared"
                print(label, second_has_entry, operand, run.returncode, result)
