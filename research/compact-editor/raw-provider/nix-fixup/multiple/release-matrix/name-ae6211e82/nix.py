"""Replay the prior release package matrix and a versioned resident suffix replacement."""
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
previous, candidate, reference, scanner, out = (Path(s).resolve() for s in sys.argv[1:])
binaries = [previous, candidate, reference]
pins = ["56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407",
        "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b",
        "8ae57fc4e893542eb4610213a53dd5c668075fd520fec8d78013798e1b97de86"]
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
assert list(map(digest, binaries)) == pins
assert digest(scanner) == "0f2d6bb31c9f5badffee5854ff60ab01dd60c22d222f62a105159c766a8f1ed1"

def replay(file, source, args):
    sys.argv = [str(file), *map(str, args)]
    exec(compile(source, str(file), "exec"), {"__file__": str(file), "__name__": "__main__"})
    return json.loads(gzip.decompress(args[-1].read_bytes()))

with TemporaryDirectory() as tmp:
    work = Path(tmp)
    packages = here.parent / "paths-d19257ac5/nix.py"
    assert digest(packages) == "30279467e7ab11291f8aadda19d5459c1ab3d0cd4f1d018e2132556437351939"
    source, count = re.subn(r"pins=\[.*?\]\n", "pins=" + repr(pins) + "\n", packages.read_text(), count=1, flags=re.S)
    assert count == 1
    data = replay(packages, source, [*binaries, scanner, work / "packages.gz"])
    data["sources"].update(candidate="ae6211e8284d19e81bcae6da2c3ed45bfc964352",
                           previous="5738d9a6cb3bf873fc59cf5767314215174d5d77")
    debug = here.parent / "resolver-5738d9a6/debug.py"
    assert digest(debug) == "48e6a38e30c66eb96921a824ae1296a1808d2a1e8957f1bf3159a07b879f2825"
    source = debug.read_text().replace('label!="previous" and kind=="changed"', 'kind=="changed"')
    data["package_debug"] = replay(debug, source, [*binaries, work / "debug.gz"])
    names = here / "needed.py"
    data["resident_suffix"] = replay(names, names.read_text(), [*binaries, work / "needed.gz"])
out.write_bytes(gzip.compress((json.dumps(data, sort_keys=True, indent=2) + "\n").encode(), mtime=0))
