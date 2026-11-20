"""Rebind or rebuild the source-qualified debug command and check the literal fixtures."""
import argparse
from functools import cache
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", type=Path, required=True, help="Lean 4.29.1 distribution root")
parser.add_argument("--product", type=Path, required=True, help="Built matched project's lean directory")
parser.add_argument("--out", type=Path, required=True, help="Fresh workspace")
parser.add_argument("--imports", type=Path, help="Verified research artifacts to reuse")
parser.add_argument("--rebuild", action="append", default=[], help="Name to rebuild along with reverse dependents")
parser.add_argument("--exe", type=Path, help="Also compare two successful literal native commands")
args = parser.parse_args()
packet = Path(__file__).resolve().parent
sdk, product, work = args.sdk.resolve(), args.product.resolve(), args.out.resolve()
work.mkdir(parents=True, exist_ok=False)
src, lib = work / "source", work / "imports"
src.mkdir()
lib.mkdir()
env = dict(os.environ, LEAN_PATH=str(lib), PATH=str(sdk / "bin") + os.pathsep + os.environ["PATH"])
catalog = json.loads(gzip.decompress((packet / "sources.json.gz").read_bytes()))
donor = "research/production-cli-parity/path-version-needs/fitting-source-choice/mode-source/public/joined-f676"
archived = subprocess.check_output(["git", "show", f"39ef2bdf1fd0d2d96c0836a3cc3a33f8d2a0c8d6:{donor}/research-sources.json.gz"], cwd=packet)
old = json.loads(gzip.decompress(archived))

@cache
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def expect(path, digest):
    if sha(path) != digest:
        raise ValueError(f"SHA-256 mismatch for {path}")

def run(command, **kw):
    return subprocess.run(command, env=env, check=True, **kw)

forced = set(args.rebuild)
if forced - catalog.keys():
    raise ValueError(f"Unknown modules {forced - catalog.keys()}")
built, pending = {}, set(catalog)
while pending:
    ready = sorted(name for name in pending if catalog[name]["direct"].keys() <= built.keys())
    if not ready:
        raise ValueError("Incomplete dependency catalogue")
    for name in ready:
        record = catalog[name]
        rel = Path(*name.split("."))
        prefix = lib / rel
        prefix.parent.mkdir(parents=True, exist_ok=True)
        rebuild = False
        if record["category"] == "research":
            source = (src / rel).with_suffix(".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            changed = (packet / "source" / rel).with_suffix(".lean")
            source.write_bytes(changed.read_bytes() if changed.exists() else old[name].encode())
            origin = (args.imports.resolve() / rel) if args.imports else None
            rebuild = origin is None or name in forced or any(built[q] for q in record["direct"])
        else:
            project = product if record["category"] == "product" else product / ".lake/packages/Cli"
            source = (project / rel).with_suffix(".lean")
            origin = project / ".lake/build/lib/lean" / rel
        expect(source, record["sourceSha"])
        deps = run([sdk / "bin/lean", "--deps", source], cwd=src, capture_output=True, text=True).stdout
        actual, standard = {}, {}
        for p in map(Path, deps.splitlines()):
            if p.is_relative_to(lib):
                dep = ".".join(p.relative_to(lib).with_suffix("").parts)
                actual[dep] = catalog[dep]["facets"]
            elif p.is_relative_to(sdk):
                standard[str(p.relative_to(sdk))] = sha(p)
            else:
                raise ValueError(f"Unexpected dependency {p}")
        if actual != record["direct"] or standard != record["sdk"]:
            raise ValueError(f"Compiler dependency mismatch on {name}")
        if rebuild:
            run([sdk / "bin/lean", "-j1", "-DwarningAsError=true", "--root=" + str(src),
                 "-o", prefix.with_suffix(".olean"), source], cwd=src)
        for suffix, digest in record["facets"].items():
            dest = Path(str(prefix) + suffix)
            if not rebuild:
                original = Path(str(origin) + suffix)
                if name in {"DebugEligibility", "DebugShell", "RawMode"}:
                    shutil.copyfile(original, dest)  # leanchecker enumerates local regular files.
                else:
                    dest.symlink_to(original)
            expect(dest, digest)
        built[name] = rebuild
        pending.remove(name)
for root in ("DebugEligibility", "DebugShell", "RawMode"):
    run([sdk / "bin/leanchecker", root], cwd=src)
records = json.loads((packet / "fixtures.json").read_text())["sources"]
inputs, emitted = work / "fixtures", work / "emitted"
inputs.mkdir()
emitted.mkdir()
for name, record in records.items():
    file = inputs / (name + ".so")
    file.write_bytes(gzip.decompress((packet / "fixtures" / (name + ".so.gz")).read_bytes()))
    expect(file, record["source"])
trial = run([sdk / "bin/lean", "--run", src / "DebugTrials.lean", emitted,
             *(inputs / (s + ".so") for s in records)], cwd=src, capture_output=True, text=True)
for name, record in records.items():
    output = emitted / (name + ".so")
    if record["refusal"]:
        assert not output.exists() and f'("{inputs / (name + ".so")}", "{record["refusal"]}")' in trial.stdout, name
    else:
        expect(output, record["output"])
        if args.exe:
            exe = args.exe.resolve()
            output = inputs / "output.so"
            output.write_bytes(b"sentinel")
            native = run([exe, "--force-rpath", "--set-rpath", "$ORIGIN/providers", "--output",
                          "output.so", "--debug", name + ".so"], cwd=inputs, text=True, capture_output=True)
            assert native.stdout == record["native"]["stdout"] and native.stderr == record["native"]["stderr"]
            assert hashlib.sha256(output.read_bytes()).hexdigest() == record["output"]
print(json.dumps({"modules":len(built), "rebuilt":sum(built.values()), "controls":len(records),
                  "nativeCompared":2 if args.exe else 0}, sort_keys=True))
