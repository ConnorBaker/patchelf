"""Check actual compiled research bindings and confirm the complete inherited source/artifact ancestry."""
import argparse
import functools
import gzip
import hashlib
import json
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("--repo",required=True,type=Path)
args=p.parse_args()
here=Path(__file__).resolve().parent
def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))
graph=load(here/"sources.json.gz")
records=load(here/"bindings.json.gz")
report=json.loads((here/"verification.json").read_text())
prior=load(args.repo/"research/dynamic-path-window/insertion/placement/comparison/package-version-sequence/bindings.json.gz")["modules"]
@functools.cache
def parents(n):
    return {n}.union(*(parents(d) for d in graph[n]["deps"]))
assert hashlib.sha256((here/"sources.json.gz").read_bytes()).hexdigest()==report["source_manifest_sha256"]
assert len(graph)==report["union"]["modules"]
changed={n for n,row in graph.items() if row["source"]!=row.get("parent_source")}
assert changed<=set(records)
expected={n for n in graph if changed&parents(n)}
assert expected==set(records)
for n, row in graph.items():
    if n in prior:
        assert row["parent_source"]==prior[n]["source_sha256"] and row["parent_artifact"]==prior[n]["artifact_sha256"],n
    if n not in records:
        assert sorted(row["deps"])==sorted(prior[n]["dependencies"]) and row["artifact"]==row["parent_artifact"],n
for n,rec in records.items():
    assert set(rec["axioms"])<={"Classical.choice","Quot.sound","propext"}
    assert rec["bindings"]=={d:graph[d]["artifact"] for d in parents(n)-{n}},n
assert sum(len(r["bindings"]) for r in records.values())==report["actual_transitive_bindings"]
assert sum(r["owned"] for r in records.values())==report["owned"]
print(f'{len(graph)} modules, {len(records)} source-reverse modules, {report["actual_transitive_bindings"]} transitive bindings')
