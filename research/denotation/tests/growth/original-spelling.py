"""Compare two realizations of one versioned package rename at the original address."""
from pathlib import Path
from struct import unpack_from
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "theory/tests"))
from needed_version import OLD, NEW, build, inspect
from needed_wire import run
from table_extent import READERS


def check(package, command, expected):
    source = build(package)
    raw = source.read_bytes()
    programs, sections = READERS["rows"](raw)
    fields, _, _, _, start, pool = READERS["roots"](raw, programs, sections)
    index, = [value for tag, value, _ in fields if tag == 1]
    base, = [value for tag, value, _ in fields if tag == 5]
    versions, = [row for _, row in sections if row[1] == 0x6ffffffe]
    assert index == unpack_from("<I", raw, versions[4] + 4)[0]
    assert READERS["spelling"](pool, index) == OLD.encode() and len(OLD) == len(NEW)

    selected, same_index = package / "selected.so", package / "same-index.so"
    run(command, "--replace-needed", OLD, NEW, "--output", selected, source)
    pos = start + index
    same_index.write_bytes(raw[:pos] + NEW.encode() + raw[pos + len(OLD):])

    # dladdr supplies the actual load base for this particular process.
    reader = """import ctypes as c, sys
d = c.CDLL(sys.argv[1])
info = (c.c_void_p * 4)()
assert c.CDLL(None).dladdr(c.cast(d.call, c.c_void_p), c.byref(info))
print(c.string_at(info[1] + int(sys.argv[2])).decode())
"""
    for file, name, answer, original_address in (
        (source, OLD, "31", OLD), (selected, NEW, "79", expected), (same_index, NEW, "79", NEW)
    ):
        seen = inspect(file)
        observed = run(sys.executable, "-c", reader, file, str(base + index)).stdout.decode().strip()
        assert (seen["needed"], seen["owner"], seen["normal"]["value"]) == ([name], name, answer)
        print(file.name, name, answer, hex(base + index), repr(observed))
        if original_address is not None:
            assert observed == original_address
    assert source.read_bytes() == raw


if __name__ == "__main__":
    with TemporaryDirectory(prefix="versioned-package-") as tmp:
        check(Path(tmp), Path(sys.argv[1]).resolve(), sys.argv[2] if len(sys.argv) > 2 else None)
