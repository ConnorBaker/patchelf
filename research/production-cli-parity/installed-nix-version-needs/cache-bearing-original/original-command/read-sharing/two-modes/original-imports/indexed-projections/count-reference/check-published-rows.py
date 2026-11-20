"""Read the section-table header and surviving rows on four pinned public outputs."""
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CACHED = next(p for p in HERE.parents if p.name == "cache-bearing-original")
FIELDS = "name type flags address offset size link info alignment entry_size".split()
EDITOR = "3c28a4889355e318c6c6ce2c9ed8bd245cb71192e475d34278cb7f28d50fa3da"


def table(image):
    assert image[:6] == b"\x7fELF\x02\x01"
    base = struct.unpack_from("<Q", image, 40)[0]
    stride, count = struct.unpack_from("<HH", image, 58)
    assert stride == 64 and base + count * stride <= len(image)
    rows = [struct.unpack_from("<IIQQQQIIQQ", image, base + stride * j) for j in range(count)]
    return base, stride, rows


def check(editor, folder, case):
    kind = case["case"]
    source = folder / "fixtures" / (kind + "-cached")
    request = (folder / "fixtures" / kind / "request").read_bytes()
    dest = folder / (kind + "-" + case["mode"])
    before = source.read_bytes()
    flags = ["--force-rpath"] if case["mode"] == "force" else []
    assert hashlib.sha256(before).hexdigest() == case["source"]
    assert hashlib.sha256(request).hexdigest() == case["request"]
    subprocess.run([editor, *flags, "--set-rpath", request, "--output", dest, source], check=True)
    after = dest.read_bytes()
    assert source.read_bytes() == before
    assert len(after) == case["size"] and hashlib.sha256(after).hexdigest() == case["output"]
    base, stride, rows = table(before)
    final_base, final_stride, survivors = table(after)
    assert (base, stride) == (final_base, final_stride) and len(rows) == len(survivors) + 1
    removed = 38  # Pinned sourceReady owner on both original fixtures.
    assert rows[removed][1] == 7
    changes = []
    for j, new_row in enumerate(survivors):
        i = j if j < removed else j + 1
        changes.extend([i, j, field, old, new] for field, old, new in zip(FIELDS, rows[i], new_row) if old != new)
    return dict(case=kind, mode=case["mode"], base=base, stride=stride, counts=[len(rows), len(survivors)],
                changes=changes, version_roots=[(j,r[6],r[7]) for j,r in enumerate(survivors) if r[1]==0x6ffffffe])


if __name__ == "__main__":
    editor = Path(sys.argv[1]).resolve()
    with editor.open("rb") as f:
        assert hashlib.file_digest(f, "sha256").hexdigest() == EDITOR
    with tempfile.TemporaryDirectory(prefix="patchelf-section-rows-") as temp:
        folder = Path(temp)
        subprocess.run([sys.executable, CACHED / "fixture-inputs/recover.py", folder / "fixtures"], check=True)
        cases = json.loads((HERE.parent / "public-cases.json").read_text())
        print(json.dumps([check(editor, folder, case) for case in cases], indent=2))
