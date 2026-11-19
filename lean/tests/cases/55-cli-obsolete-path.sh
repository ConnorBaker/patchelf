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
        self.dynamic = next(s for s in sections if s[1] == 6)
        self.pool = sections[self.dynamic[6]]
        self.dynsym = next(s for s in sections if s[1] == 11)
        self.need = next(s for s in sections if s[1] == 0x6ffffffe)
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

    for kind in ("needed", "symbol", "file", "aux"):
        image = bytearray(original)
        off, fmt = view.alias(kind)
        struct.pack_into("<"+fmt, image, off, path+1)
        check(kind, image, "set-rpath", "/other", [b"/other"], True, kind)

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
PY
