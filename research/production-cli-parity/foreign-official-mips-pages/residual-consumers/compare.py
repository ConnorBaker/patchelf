"""Compare the search-path selector and the old-spelling reference scan."""
import argparse
import gzip
import hashlib
from itertools import product
import json
from pathlib import Path
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("repository", type=Path)
parser.add_argument("editor", type=Path)
parser.add_argument("--upstream", default="2b4b49d36b62690860414dd127f567be4f1f3208")
args = parser.parse_args()
original = gzip.decompress((Path(__file__).resolve().parents[1] /
                            "version-filename-origin/source.gz").read_bytes())
sha = lambda data: hashlib.sha256(data).hexdigest()
with tempfile.TemporaryDirectory(prefix="patchelf-residual-review-") as name:
    work = Path(name)
    for source in ["patchelf.cc", "patchelf.h", "elf.h"]:
        (work / source).write_bytes(subprocess.check_output(
            ["git", "-C", args.repository, "show", args.upstream + ":src/" + source]))
    upstream = work / "upstream"
    subprocess.run(["c++", "-std=c++17", "-O1", work / "patchelf.cc", "-o", upstream], check=True)

    def tables(data):
        shoff = struct.unpack_from("<I", data, 32)[0]
        size, count = struct.unpack_from("<HH", data, 46)
        sections = [struct.unpack_from("<10I", data, shoff + i * size) for i in range(count)]
        dyn = next(row for row in sections if row[1] == 6)
        pool = sections[dyn[6]]
        rows = list(struct.iter_unpack("<II", data[dyn[4]:dyn[4] + dyn[5]]))
        return dyn[4], rows, data[pool[4]:pool[4] + pool[5]]

    base, rows, _ = tables(original)
    terminator = next(i for i, (tag, _) in enumerate(rows) if tag == 0)
    path = next(val for tag, val in rows[:terminator] if tag == 15)
    results = []
    cases = [("unchanged", 0), ("unknown", 0x6000ffff), ("needed", 1)]
    for occupied, (name, tag) in product([True, False], cases):
        data = bytearray(original)
        assert data[0x7d8] == 0 and rows[terminator + 1] == (0, 0)
        data[0x7d8] = int(occupied)
        if tag:
            struct.pack_into("<II", data, base + 8 * (terminator + 1), tag, path)
        name = ("occupied-" if occupied else "free-") + name
        src = work / name
        src.write_bytes(data)
        for label, editor in [("upstream", upstream), ("lean", args.editor.resolve())]:
            out = work / (name + "-" + label)
            run = subprocess.run([editor, "--force-rpath", "--set-rpath", "$ORIGIN/libs",
                                  "--output", out, src], capture_output=True, text=True)
            result = dict(case=name, editor=label, source=sha(data), status=run.returncode,
                          diagnostic=run.stderr.strip(), published=out.exists())
            if run.returncode == 0:
                new = out.read_bytes()
                _, active, pool = tables(new)
                stop = next(i for i, (t, _) in enumerate(active) if t == 0)
                selected = next(val for t, val in active[:stop] if t == 15)
                spelling = lambda index: pool[index:].split(b"\0", 1)[0].decode("ascii")
                result.update(output=sha(new), size=len(new), requested=spelling(selected),
                              previousIndex=spelling(path), suffix=active[stop + 1:],
                              suffixUnchanged=active[stop + 1:] == list(struct.iter_unpack(
                                  "<II", data[base + 8*(terminator + 1):base + len(rows)*8])))
                assert result["requested"] == "$ORIGIN/libs"
            assert src.read_bytes() == data
            results.append(result)
    print(json.dumps(dict(upstream=args.upstream, lean=sha(args.editor.read_bytes()),
                          results=results), indent=2))
