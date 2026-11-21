"""Which section-name observations survive a RUNPATH tag word inside .shstrtab?"""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

from alias_sequence import make_package
from replay import dynamic, lookup, paths


def sections(image):
    base, = struct.unpack_from("<Q", image, 40)
    size, count, names = struct.unpack_from("<HHH", image, 58)
    rows = [struct.unpack_from("<IIQQQQIIQQ", image, base + i * size) for i in range(count)]
    start, length = rows[names][4:6]
    table = image[start:start + length]
    labels = [bytes(table[row[0]:table.index(0, row[0])]) for row in rows]
    return base, size, names, rows, table, labels


def source_layout(original, mode):
    image = bytearray(original)
    base, size, owner, rows, table, labels = sections(image)
    dyn, _ = dynamic(image)
    site = [pos for pos, tag, _ in dyn if tag == 29][-1]
    if mode == "empty":
        # A nonallocated, zero-sized PROGBITS contributes no file bytes.
        pos = base + labels.index(b".comment") * size
        struct.pack_into("<QQ", image, pos + 24, site + 1, 0)
        return image, site
    live = mode == "observed"
    # Extend the original nonallocated name table backwards across this tag.
    # The original leading and trailing NUL are valid in the extended view.
    start = image.rindex(0, 0, site)
    delta = rows[owner][4] - start
    assert delta > 0 and table[-1] == 0 and len(rows) == len(labels)
    for i, row in enumerate(rows):
        offset = row[0] + delta if row[0] else 0
        if live and labels[i] == b".comment":
            offset = site - start
        struct.pack_into("<I", image, base+i*size, offset)
    struct.pack_into("<QQ", image, base+owner*size+24, start, delta+len(table))
    new = sections(image)[5]
    assert new == [(b"\x1d" if live and name == b".comment" else name) for name in labels]
    assert labels.count(b".comment") == 1
    return image, site


def run(editor):
    editor = Path(editor).resolve()
    results = []
    with TemporaryDirectory() as directory:
        root = Path(directory)
        library, originals = make_package(root, True)
        for mode in ("unobserved", "observed", "empty"):
            source, site = source_layout(originals["shared"], mode)
            library.write_bytes(source)
            assert lookup(root)[0] == 11
            args = [editor, "--force-rpath", "--set-rpath", "old", library]
            proc = subprocess.run(args, capture_output=True)
            out = library.read_bytes()
            before, after = sections(source), sections(out)
            def selectors(view):
                return [next(i for i,r in enumerate(view[3]) if r[1] == 6),
                        view[5].index(b".dynstr")]
            changed = [[i, a.hex(), b.hex()] for i,(a,b) in
                       enumerate(zip(before[5],after[5],strict=True)) if a != b]
            rc, binding = lookup(root)
            expected = source.copy()
            expected[site] = 15
            results.append(dict(mode=mode, status=proc.returncode, stderr=proc.stderr.decode(),
                                tag_only=out==expected, unchanged=out==source, before=selectors(before), after=selectors(after),
                                equal_name_pool=before[4]==after[4], changed_names=changed,
                                paths=paths(out), guest=rc, binding=binding))
    return dict(editor=hashlib.sha256(editor.read_bytes()).hexdigest(), cases=results)


if __name__ == "__main__":
    results = [run(editor) for editor in sys.argv[1:]]
    assert results[0]["editor"] == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
    for case in results[0]["cases"]:
        assert case["tag_only"] and case["before"] == case["after"]
        assert case["equal_name_pool"] == (case["mode"] == "empty")
        assert [row[1:] for row in case["changed_names"]] == ([["1d","0f"]] if case["mode"] == "observed" else [])
        assert case["guest"] == 22
    print(json.dumps(results, indent=2))
