"""Can the observed names of these upstream ELF files fit in a single string table?"""
import hashlib
import json
from pathlib import Path
import runpy
import shlex
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
table = runpy.run_path(str(HERE / "symbol-relocations.py"))["table"]


def pack(names):
    """Shortest nonempty ELF string table when these names may be reindexed freely."""
    maximal = sorted(s for s in names if s and not any(t != s and t.endswith(s) for t in names))
    pool = b"\0" + b"".join(s + b"\0" for s in maximal)
    assert all(b"\0" not in name and name + b"\0" in pool for name in names)
    return pool


def read(source):
    data, width, endian, _, _, _, named = table(source)
    table_index, strings = named[".dynstr"]
    pool = data[strings[4]:strings[4] + strings[5]]
    def name(index):
        return pool[index:pool.index(0, index)]
    symbols, dynamic = (named[key][1] for key in (".dynsym", ".dynamic"))
    assert symbols[6] == dynamic[6] == table_index
    names = {name(struct.unpack_from(endian + "I", data, pos)[0])
             for pos in range(symbols[4], symbols[4] + symbols[5], symbols[9])}
    for pos in range(dynamic[4], dynamic[4] + dynamic[5], dynamic[9]):
        tag, index = struct.unpack_from(endian + ("II" if width == 4 else "QQ"), data, pos)
        if tag == 0:
            break
        if tag in (1, 14, 15, 29):
            names.add(name(index))
    versions = set()
    if ".gnu.version_r" in named:
        section = named[".gnu.version_r"][1]
        assert section[6] == table_index
        pos = section[4]
        for _ in range(section[7]):
            _, count, provider, aux, step = struct.unpack_from(endian + "HHIII", data, pos)
            versions.add(name(provider))
            cursor = pos + aux
            for _ in range(count):
                _, _, _, version, advance = struct.unpack_from(endian + "IHHII", data, cursor)
                versions.add(name(version))
                cursor += advance
            pos += step
    return len(pool), names, versions


def check(editors):
    cases = json.loads((ROOT / "editor/tests/upstream-suite.json").read_text())["official_prebuilt_sources"]["cases"]
    assert pack({b"libfoo", b"foo", b"oo", b"bar"}) == b"\0bar\0libfoo\0"
    with TemporaryDirectory() as tmp:
        for fixture, case in cases.items():
            source = ROOT / "tests/no-rpath-prebuild" / fixture
            assert hashlib.sha256(source.read_bytes()).hexdigest() == case["source_sha256"]
            args = shlex.split(case["compound"])[1:-1]
            path = args[args.index("--set-rpath") + 1].encode()
            old, names, versions = read(source)
            minimal = len(pack(names | versions | {path}))
            assert len(pack(names | versions)) == old and minimal == old + len(path) + 1
            assert len(pack(names | {path})) > old
            sizes = []
            for tool in editors:
                dest = Path(tmp) / "published"
                subprocess.run([tool, *args, "--output", dest, source], check=True)
                size, final, final_versions = read(dest)
                assert final == names | {path} and final_versions == versions and size >= minimal
                sizes.append(size)
            print(fixture, old, minimal, *sizes)


if __name__ == "__main__":
    check([Path(exe).resolve() for exe in sys.argv[1:]])
