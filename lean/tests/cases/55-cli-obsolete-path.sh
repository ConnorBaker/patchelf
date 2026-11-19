#!/bin/sh -eu
# Properties of the emitted file and its actual string consumers.
cd "$(dirname "$0")/.."
: "${PATCHELF_BIN:=$(pwd)/../.lake/build/bin/patchelf}"
export PATCHELF_BIN
python3 - <<'PY'
import os
from pathlib import Path
import struct
import subprocess
import tempfile

tool = os.environ["PATCHELF_BIN"]
# Optional comparison with the specific C++ version whose alias bug we reproduce.
upstream = os.environ.get("PATCHELF_UPSTREAM_2B4B49D")
old = b"/obsolete-store-REFERENCE"

class Elf:
    def __init__(self, data):
        self.data = data
        h = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
        sections = [struct.unpack_from("<IIQQQQIIQQ", data, h[6]+i*h[11])
                    for i in range(h[12])]
        self.headers = [h[6]+i*h[11] for i in range(h[12])]
        self.sections = sections
        self.dynamic = next(s for s in sections if s[1] == 6)
        self.pool = sections[self.dynamic[6]]
        self.dynsym = next(s for s in sections if s[1] == 11)
        self.need = next((s for s in sections if s[1] == 0x6ffffffe), None)
        self.rows = []
        for at in range(self.dynamic[4], self.dynamic[4]+self.dynamic[5], 16):
            tag, value = struct.unpack_from("<QQ", data, at)
            self.rows.append((tag, value, at))
            if tag == 0:
                break

    def string(self, off):
        at = self.pool[4] + off
        return bytes(self.data[at:self.data.index(0, at)])

    def values(self, tag):
        return [value for kind, value, _ in self.rows if kind == tag]

    def alias(self, kind):
        if kind == "needed": return next(at+8 for tag, _, at in self.rows if tag == 1), "Q"
        if kind == "symbol": return self.dynsym[4]+24, "I"
        if kind == "file": return self.need[4]+4, "I"
        if kind == "aux":
            rel, = struct.unpack_from("<I", self.data, self.need[4]+8)
            return self.need[4]+rel+8, "I"
        raise AssertionError(kind)

with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    src = root/"linked"
    subprocess.run([os.environ.get("CC", "cc"), "-x", "c", "-", "-o", src,
                    "-Wl,-rpath,"+old.decode()],
        input=b'#include <stdio.h>\nint main(void){return puts("ok") < 0;}\n', check=True)
    original = src.read_bytes()
    if original[:6] != b"\x7fELF\x02\x01":
        raise SystemExit(77)
    view = Elf(original)
    path, = view.values(29)
    assert view.string(path) == old

    def check(label, image, op, argument, expect, retained, alias=None):
        source = root/(label+".in")
        source.write_bytes(image)
        for exe, prefix in [(tool, "")] + ([(upstream, "--")] if upstream else []):
            output = root/(label+prefix+".out")
            subprocess.run([exe, prefix+op, *([argument] if argument is not None else []),
                            "--output", output, source], check=True)
            assert source.read_bytes() == image
            data = output.read_bytes()
            result = Elf(data)
            values = result.values(15) + result.values(29)
            assert [result.string(v) for v in values] == expect, (label, exe)
            # In upstream 2b4b49d modifyRPath copies the .dynstr header.
            # Its address fails forAllStringReferences' sh_link identity test.
            ignored_version = bool(prefix) and alias in ("file", "aux")
            assert (old+b"\0" in data) == (retained and not ignored_version), (label, exe)
            if label == "equal-number":
                assert result.values(0x6ffffffb) == [path+1], (label, exe)
            if alias is not None:
                off, fmt = result.alias(alias)
                idx, = struct.unpack_from("<"+fmt, data, off)
                assert result.string(idx) == (b"other" if ignored_version else old[1:]), (label, exe)
            if label in ("short", "long", "shrink", "remove"):
                output.chmod(0o755)
                assert subprocess.check_output([output]) == b"ok\n", (label, exe)

    for label, arg in [("short", "/other"), ("long", "/a-much-longer-replacement-library-search-path")]:
        check(label, original, "set-rpath", arg, [arg.encode()], False)
    check("shrink", original, "shrink-rpath", None, [b""], False)
    check("remove", original, "remove-rpath", None, [], True)

    for kind in ["needed", "symbol"] + (["file", "aux"] if view.need else []):
        image = bytearray(original)
        off, fmt = view.alias(kind)
        struct.pack_into("<"+fmt, image, off, path+1)
        check(kind, image, "set-rpath", "/other", [b"/other"], True, kind)

    # Numeric DT_FLAGS_1 can equal a path index without naming a string.
    image = bytearray(original)
    flags_row, = [at for tag, _, at in view.rows if tag == 0x6ffffffb]
    struct.pack_into("<Q", image, flags_row+8, path+1)
    check("equal-number", image, "set-rpath", "/other", [b"/other"], False)

    # A reference to a longer string also aliases a path naming its suffix.
    image = bytearray(original)
    path_row, = [at for tag, _, at in view.rows if tag == 29]
    off, fmt = view.alias("needed")
    struct.pack_into("<"+fmt, image, off, path)
    struct.pack_into("<Q", image, path_row+8, path+1)
    check("prefix", image, "set-rpath", "/other", [b"/other"], True)

    # ld reserves unused dynamic rows after the first DT_NULL.
    image = bytearray(original)
    hidden = view.rows[-1][2]+16
    assert hidden+16 <= view.dynamic[4]+view.dynamic[5]
    struct.pack_into("<QQ", image, hidden, 1, path+1)
    check("after-null", image, "shrink-rpath", None, [b""], True)

    # Two physical GNU_VERNEED sections have ambiguous ownership. The normal
    # source reader rejects this before any output, even with identical bodies.
    if view.need:
        image = bytearray(original)
        duplicate = next(i for i, s in enumerate(view.sections)
                         if s[1] in (1, 2) and not s[2] & 2)
        struct.pack_into("<IIQQQQIIQQ", image, view.headers[duplicate], *view.need)
        source, output = root/"duplicate.in", root/"duplicate.out"
        source.write_bytes(image)
        r = subprocess.run([tool, "set-rpath", "/other", "--output", output, source],
                           capture_output=True)
        assert r.returncode == 2 and b"typesNotDistinct" in r.stderr and not output.exists(), r

    # A legal source for the production reader and validator can overlap the
    # path slot with the eight bytes of GNU_STACK.p_paddr in the PHT.
    pool_at = 64 + 2*56 + 24
    pool = b"\0/old\0"
    names = b"\0.shstrtab\0.dynstr\0.dynamic\0"
    data = bytearray(2304)
    struct.pack_into("<16sHHIQQQIHHHHHH", data, 0, b"\x7fELF\2\1\1"+bytes(9),
                     3, 62, 1, 0, 64, 2048, 0, 64, 56, 3, 64, 4, 1)
    dyn = b"".join(struct.pack("<QQ", *d) for d in [(5,pool_at),(10,len(pool)),(29,1),(0,0)])
    programs = [(1,7,0,0,0,len(data),len(data),4096), (2,6,1536,1536,1536,len(dyn),len(dyn),8),
                (0x6474e551,6,0,0,0,0,0,16)]
    for i, row in enumerate(programs):
        struct.pack_into("<IIQQQQQQ", data, 64+i*56, *row)
    sections = [(1,3,0,0,512,len(names),0,0,1,0), (11,3,2,pool_at,pool_at,len(pool),0,0,1,0),
                (19,6,3,1536,1536,len(dyn),2,0,8,16)]
    for i, row in enumerate(sections, 1):
        struct.pack_into("<IIQQQQIIQQ", data, 2048+i*64, *row)
    for start, content in [(512,names),(pool_at,pool),(1536,dyn)]:
        data[start:start+len(content)] = content
    source, output = root/"paddr.in", root/"paddr.out"
    source.write_bytes(data)
    subprocess.run([tool, "set-rpath", "", "--output", output, source], check=True)
    assert subprocess.check_output([tool, "print-rpath", output]) == b"\n"
    assert output.read_bytes()[pool_at:pool_at+8] == data[pool_at:pool_at+8]

PY
