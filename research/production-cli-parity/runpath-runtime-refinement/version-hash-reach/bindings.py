"""Record actual local compiler dependencies and verify their source and artifact identities."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
for arg in ("lean", "project", "built"):
    parser.add_argument("--" + arg, type=Path, required=True)
a = parser.parse_args()
built = a.built.resolve()
packet = Path(__file__).resolve().parent
report = json.loads((built / "report.json").read_text())
sdk = a.lean.resolve().parent.parent
sources = {}
artifacts = {}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

for name, data in report["production_fresh"].items():
    source = a.project.resolve() / name
    assert digest(source) == data["source"]
    root = built / Path(name).parent
    for filename, expected in data["artifacts"].items():
        assert digest(root / filename) == expected
    module = ".".join(Path(name).with_suffix("").parts)
    sources[module] = source
    artifacts[module] = data["artifacts"][source.stem + ".olean"]
for module, expected in report["research_source"].items():
    source = packet / (module + ".lean")
    assert digest(source) == expected
    assert digest(built / (module + ".olean")) == report["artifacts"][module]
    sources[module] = source
    artifacts[module] = report["artifacts"][module]
graph = {}
for module, source in sources.items():
    reads = subprocess.check_output([a.lean.resolve(), "--deps", source],
        env={**os.environ, "LEAN_PATH": str(built)}, text=True)
    local = set()
    for line in reads.splitlines():
        path = Path(line).resolve()
        if path.is_relative_to(built):
            dependency = ".".join(path.relative_to(built).with_suffix("").parts)
            assert digest(path) == artifacts[dependency]
            local.add(dependency)
        elif not path.is_relative_to(sdk):
            raise RuntimeError(f"unregistered import {path}")
    graph[module] = sorted(local)

def closure(name):
    return {name}.union(*(closure(d) for d in graph[name]))

print(json.dumps({"project_modules": len(sources), "direct": graph,
                  "transitive": {n: sorted(closure(n) - {n}) for n in sources},
                  "transitive_count": sum(len(closure(n))-1 for n in sources)}, indent=2))
