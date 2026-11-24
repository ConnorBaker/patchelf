"""Replay the installed package and four-group comparisons against the two specified releases."""
from pathlib import Path
import hashlib
import sys

here = Path(__file__).resolve().parent
mode, *arguments = sys.argv[1:]
archive = here.parent / "assignment-e19d4a52d"
old_revision = "e19d4a52d6578db1f74769b39f1a588e74f22c8a"
new_revision = "dcf73c108dd5898487b04e2fc040123352aae904"
old_sha = "37f2143c2b71129c28c8e50921b9bcf5c097dbc4bd416bae5e3acda31d527b3a"
new_sha = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"

if mode == "installed":
    prior = here.parent / "name-ae6211e82/nix.py"
    digest = "55953faab9a5b19553f11fd6d0a14fb580497d87e5a204d662c6922685ecb2fd"
    rebind = {
        "7913bdc46824e32b41fb4b2d06155e751d4d3b0c41ba1b9c0347f9f46525520b": new_sha,
        "56b4093d5941148241577a3866d540587e1a3b84fde3d9b2843ab823050a3407": old_sha,
        "8ae57fc4e893542eb4610213a53dd5c668075fd520fec8d78013798e1b97de86": "3c651955477ea63dd3bf9f00c5d3353feae9c06a520ed4ed4af31e6666a38808",
        "ae6211e8284d19e81bcae6da2c3ed45bfc964352": new_revision,
        "5738d9a6cb3bf873fc59cf5767314215174d5d77": old_revision,
    }
elif mode == "maintained":
    prior = archive / "maintained.py"
    digest = "378cc7a892a3bd4d901f5bd2905a28fb2764c1d1ff832f2a7c74da046e920d7c"
    rebind = {old_revision: new_revision, old_sha: new_sha,
              "ae6211e8284d19e81bcae6da2c3ed45bfc964352": old_revision,
              'spec["tools"]["editor"]': repr(old_sha)}
else:
    raise SystemExit("expected installed or maintained")
assert hashlib.sha256(prior.read_bytes()).hexdigest() == digest
source = prior.read_text()
for old, new in rebind.items():
    assert source.count(old) == 1
    source = source.replace(old, new)
sys.argv = [str(prior), *arguments]
exec(compile(source, str(prior), "exec"), {"__file__": str(prior), "__name__": "__main__"})

if mode == "installed":
    import gzip
    import json
    original = json.loads(gzip.decompress((archive / "nix.json.gz").read_bytes()))
    recent = json.loads(gzip.decompress(Path(arguments[-1]).read_bytes()))
    original["sources"].update(previous=old_revision, candidate=new_revision)
    for group in (original, *(original[key] for key in ("cache", "package_debug", "path_png", "resident_suffix"))):
        group["editors"].update(previous=old_sha, candidate=new_sha)
    original["late_png"]["editors"].update(selected=old_sha, joined=new_sha)
    assert original == recent
