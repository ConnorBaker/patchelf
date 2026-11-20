"""Check independently emitted counted setter candidates on native AArch64 glibc."""
import argparse
import json
import hashlib
from pathlib import Path
import struct
import subprocess
import tempfile

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("candidates", type=Path)
p.add_argument("editor", type=Path, help="frozen public printer")
args = p.parse_args()

def linked(data, n):
    table, = struct.unpack_from("<Q", data, 40)
    step, count = struct.unpack_from("<HH", data, 58)
    rows = [struct.unpack_from("<II4QII2Q", data, table+i*step) for i in range(count)]
    dynamic, = [s for s in rows if s[1] == 6]
    pool = rows[dynamic[6]]
    assert pool[1] == 3 and pool[4]+pool[5] <= len(data)
    paths = []
    for tag, index in struct.iter_unpack("<QQ", data[dynamic[4]:dynamic[4]+dynamic[5]]):
        if tag == 0:
            break
        if tag in (15, 29):
            assert index+n <= pool[5]
            paths.append((tag, data[pool[4]+index:pool[4]+index+n]))
    value, = paths
    return value

cases = []
with tempfile.TemporaryDirectory() as t:
    read = Path(t) / "loaded"
    subprocess.run(["cc", "-Wall", "-Wextra", "-Werror", Path(__file__).with_name("loaded.c"),
                    "-ldl", "-o", read], check=True)
    for label, raw in [("head", b"\0tail\xfe"), ("mid", b"/p\0tail\xff"),
                       ("same", b"/independent/sufficiently/long/lookup/path\0suffix")]:
        for mode, tag in [("run", 29), ("force", 15)]:
            for source in ["p0m0", "p0m1", "p1m0", "p1m1"]:
                path = (args.candidates / f"{source}-raw-move-{label}-{mode}.so").resolve()
                data = path.read_bytes()
                assert linked(data, len(raw)+1) == (tag, raw+b"\0")
                loaded_tag, payload = subprocess.check_output([read, path, str(len(raw)+1)]).decode().split()
                actual = bytes.fromhex(payload)
                visible = raw.split(b"\0", 1)[0]
                assert int(loaded_tag) == tag and actual.startswith(visible+b"\0")
                assert subprocess.check_output([args.editor, "--print-rpath", path]) == visible+b"\n"
                cases.append(dict(case=path.name, sha256=hashlib.sha256(data).hexdigest(),
                                  linked_counted=True, loaded_visible=True, exported_stub=True,
                                  loaded_counted=actual == raw+b"\0"))
print(json.dumps(cases, indent=2))
