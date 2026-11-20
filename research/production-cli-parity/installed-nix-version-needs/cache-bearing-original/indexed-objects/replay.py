"""Compile indexed-object consumers and rerun optional original-file controls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk-bin", type=Path, required=True)
parser.add_argument("--cache-imports", type=Path, required=True)
parser.add_argument("--public-imports", type=Path, required=True)
parser.add_argument("--work", type=Path, required=True)
for fixture in ("cli", "lib"):
    parser.add_argument("--" + fixture, type=Path)
    parser.add_argument("--" + fixture + "-out", type=Path)
    parser.add_argument("--" + fixture + "-altered", type=Path)
args = parser.parse_args()
work = args.work.resolve()
work.mkdir(parents=True, exist_ok=False)
sdk = args.sdk_bin.resolve()
env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"],
           LEAN_PATH=os.pathsep.join(map(str, (work, args.cache_imports.resolve(), args.public_imports.resolve()))))
def run(command):
    return subprocess.run(command, cwd=work, env=env, text=True, check=True, stdout=subprocess.PIPE).stdout.strip()
leaves = "CacheObjectMemory CacheObjectTables CacheObjectAcquire CacheObjectRoles CacheObjectWorlds CacheIndexedObjects CacheObjectFinish".split()
checks = {}
for leaf in leaves:
    src = (here / (leaf + ".lean")).read_bytes()
    (work / (leaf + ".lean")).write_bytes(src)
    checks[leaf] = run([sdk / "lean", "-DwarningAsError=true", "-o", leaf + ".olean", leaf + ".lean"])
run([sdk / "leanchecker", "CacheObjectFinish"])
outcomes = {}
for kind, pos in (("cli", 1576406), ("lib", 1810093)):
    original = getattr(args, kind)
    if original is None:
        continue
    original = original.resolve()
    outcomes[kind] = dict(source=hashlib.sha256(original.read_bytes()).hexdigest())
    for event in ("plain", "equal", "changed"):
        result = run([sdk / "lean", "--run", here / "Witness.lean", original, str(pos), event])
        expected = "source refused: unlicensed original version read" if event == "changed" else "source passed:"
        if not result.startswith(expected):
            raise ValueError((kind, event, result))
        outcomes[kind][event] = result
    for label, expected in (("out", "Except.ok ()"), ("altered", 'Except.error "initial object data changed"')):
        path = getattr(args, kind + "_" + label)
        if path is None:
            continue
        result = run([sdk / "lean", "--run", here.parent / "Objects.lean", original, path.resolve()])
        if expected not in result:
            raise ValueError((kind, label, result))
        outcomes[kind][label] = result
print(json.dumps(dict(compiled=checks, controls=outcomes), indent=2))
