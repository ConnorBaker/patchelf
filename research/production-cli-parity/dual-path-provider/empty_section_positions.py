"""Check ordinary same-text SET at both endpoints and the interior of DYNAMIC."""
from pathlib import Path
import json
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from alias_sequence import make_package
from retag_section_names import sections
from replay import dynamic, lookup, paths


def compare(editor):
    editor = Path(editor).resolve()
    with TemporaryDirectory() as t:
        root = Path(t)
        library, sources = make_package(root, False)
        src = bytearray(sources["separate"])
        records, _ = dynamic(src)
        tail = next(pos for pos, tag, _ in records if tag == 15)
        struct.pack_into("<qQ", src, tail, 0, 0)
        base, stride, _, rows, _, labels = sections(src)
        change = base + labels.index(b".comment") * stride + 24
        begin, size = rows[labels.index(b".dynamic")][4:6]
        active_size = tail + 16 - begin
        assert 1 < active_size < size - 1
        results = []
        for point, length in [(0,0),(1,0),(active_size-1,0),(active_size,0),(size-1,0),(size,0),
                              (1,1),(active_size-1,1),(active_size,1),(size-1,1)]:
            original = src.copy()
            struct.pack_into("<QQ", original, change, begin+point, length)
            library.write_bytes(original)
            assert paths(original) == [[29, "libdemo.so"]] and lookup(root)[0] == 22
            proc = subprocess.run([editor, "--force-rpath", "--set-rpath", "libdemo.so", library],
                                  capture_output=True)
            out = library.read_bytes()
            _, _, _, out_rows, _, out_labels = sections(out)
            d, n = out_rows[out_labels.index(b".dynamic")][4:6]
            c, m = out_rows[out_labels.index(b".comment")][4:6]
            results.append(dict(emitted_declared_overlap=(max(d,c)<min(d+n,c+m)), emitted_dynamic_size=n,
                                changed_byte_count=sum(x!=y for x,y in zip(out,original)) + abs(len(out)-len(original)), relative=point, size=length, table_size=size, active_size=active_size,
                                status=proc.returncode, paths=paths(out), guest=lookup(root)[0],
                                unchanged=(out==original), error=proc.stderr.decode().strip()))
        return results


if __name__ == "__main__":
    import hashlib
    print(json.dumps({hashlib.sha256(Path(p).read_bytes()).hexdigest(): compare(p)
                      for p in sys.argv[1:]}, indent=2))
