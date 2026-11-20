"""Check each actual transitive project artifact selected at compile time."""
import gzip
import json
from pathlib import Path
here = Path(__file__).resolve().parent
receipt = json.loads(gzip.decompress((here / 'bindings.json.gz').read_bytes()))
verified = json.loads((here / 'verification.json').read_text())
graph, fresh = receipt['modules'], receipt['fresh']
def parents(name):
    todo = list(graph[name]['dependencies'])
    result = set()
    while todo:
        dep = todo.pop()
        if dep not in result:
            result.add(dep)
            todo.extend(graph[dep]['dependencies'])
    return result
total = available = owned = 0
for n, record in fresh.items():
    assert set(record['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    owned += record['owned']
    for p in parents(n):
        assert record['inputs'][p] == graph[p]['artifact_sha256'], (n, p)
        total += 1
    for p, artifact in record['inputs'].items():
        if p not in fresh:
            assert artifact == graph[p]['artifact_sha256'], (n, p)
            available += 1
for n in set(graph) - set(fresh):
    assert not (parents(n) & set(verified['changed_parent'])), n
assert total == verified['actual_transitive_bindings']
assert available == verified['unchanged_available_verified'] and owned == verified['owned']
print(f'{total} transitive bindings, {available} unchanged available bindings, {owned} declarations')
