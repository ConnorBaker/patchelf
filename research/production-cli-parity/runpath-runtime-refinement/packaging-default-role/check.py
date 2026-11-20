"""Verify the source overlay, the complete source-reverse rebuild and its historical bindings."""
import functools
import gzip
import hashlib
import json
from pathlib import Path

here = Path(__file__).resolve().parent
previous = here.parent / "packaging-optional-role"
original = json.loads(gzip.decompress((previous / "sources.json.gz").read_bytes()))
changed = json.loads((here / "sources.json").read_bytes())
fresh = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
report = json.loads((here / "verification.json").read_bytes())
sha = lambda data: hashlib.sha256(data).hexdigest()
assert report["parent_roster"] == sha((previous / "sources.json.gz").read_bytes())


@functools.cache
def ancestors(n):
    return {n}.union(*(ancestors(d) for d in original[n]["deps"]))


reverse = {n for n in original if changed.keys() & ancestors(n)}
assert reverse == fresh.keys()
for n, expected in changed.items():
    raw = (here/"sources"/(n+".lean")).read_bytes()
    assert sha(raw) == expected == fresh[n]["source"]
for n, rec in fresh.items():
    assert rec["deps"] == original[n]["deps"]
    assert rec["source"] == changed.get(n,original[n]["source"])
    assert set(rec["axioms"]) <= {"Classical.choice", "Quot.sound", "propext"}
    assert rec["bindings"] == {d:(fresh[d] if d in fresh else original[d])["artifact"]
                               for d in ancestors(n) - {n}}
assert report["transitive_bindings"] == sum(len(r["bindings"]) for r in fresh.values())
assert report["owned"] == sum(r["owned"] for r in fresh.values())
for root in report["roots"]:
    names = ancestors(root)
    rows = [fresh[n] if n in fresh else original[n] for n in names]
    assert report["roots"][root] == {"modules":len(names), **{k:sum(r[k] for r in rows)
                                            for k in ("physical","nonblank")}}
print(json.dumps(report,indent=2))
