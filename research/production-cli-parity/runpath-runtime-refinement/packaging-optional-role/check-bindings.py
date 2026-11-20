"""Validate the two selected parent ancestries and every freshly compiled transitive binding."""
import argparse, functools, gzip, hashlib, json
from pathlib import Path
here=Path(__file__).resolve().parent
def load(n):return json.loads(gzip.decompress((here/n).read_bytes()))
graph=load("sources.json.gz");records=load("bindings.json.gz")
audit=json.loads((here/"verification.json").read_text())
assert hashlib.sha256((here/"sources.json.gz").read_bytes()).hexdigest()==audit["source_roster_sha256"]
@functools.cache
def parents(n):
    return {n}.union(*(parents(d) for d in graph[n]["deps"]))
for n,row in graph.items():
    if "reuse" in row:
        assert n not in records
        for d in parents(n):
            current=graph[d];original=current["parents"][row["reuse"]]
            assert all(current[key]==original[key] for key in ("source","artifact")) and set(current["deps"])==set(original["deps"]),(n,d)
    else:
        rec=records[n]
        assert set(rec["axioms"])<={"Classical.choice","propext","Quot.sound"}
        assert rec["bindings"]=={d:graph[d]["artifact"] for d in parents(n)-{n}},n
assert sum(len(r["bindings"]) for r in records.values())==audit["transitive_bindings"]
assert sum(r["owned"] for r in records.values())==audit["owned"]
for n,r in audit["roots"].items():
    c=parents(n)
    assert (len(c),sum(graph[d]["physical"] for d in c),sum(graph[d]["nonblank"] for d in c))==(r["modules"],r["physical"],r["nonblank"])
print(f'{len(graph)} modules, {len(records)} freshly compiled, {audit["transitive_bindings"]} fresh transitive project bindings')
