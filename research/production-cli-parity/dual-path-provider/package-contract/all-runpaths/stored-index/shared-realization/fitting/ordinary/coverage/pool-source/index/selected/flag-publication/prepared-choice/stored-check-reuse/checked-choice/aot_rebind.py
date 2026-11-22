"""Re-elaborate all 12 file-proof clients on the authenticated native 78a56f product."""
from pathlib import Path
import argparse
import gzip
import json
import os
import runpy
import shutil
import subprocess
import tempfile
from measure import closure, facets, sha
from verify_imports import observe, original

here = Path(__file__).resolve().parent
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("sdk", type=Path)
p.add_argument("prefix", type=Path, help="normal product lean/ directory or a flat authenticated source/facet copy")
p.add_argument("main", type=Path, help="native main.json.gz")
p.add_argument("--receipt", type=Path)
args = p.parse_args()
sdk, prefix, main = (x.resolve() for x in (args.sdk, args.prefix, args.main))
assert sha(main) == "50ec72b7c34eb063bc841e2c02244d76fb6e7e2176e7ec77dbfa3d106857f6e0"
native = json.loads(gzip.decompress(main.read_bytes()))
assert native["source"] == "78a56f80301d39715282834baaebac57cf3c99fb"
# A normal Lake checkout separates source, project and Cli outputs. Flatten only this disposable view.
lake = prefix / ".lake"
if lake.is_dir():
    product = prefix
    flat = tempfile.TemporaryDirectory(prefix="aot-choice-lower-")
    prefix = Path(flat.name)
    for n, m in native["modules"].items():
        stem = Path(*n.split("."))
        root = lake / ("packages/Cli/.lake/build/lib/lean" if n.startswith("Cli.") else "build/lib/lean")
        for ext in [".lean", *m["facets"]]:
            source = product / m["source"] if ext == ".lean" else (root / stem).with_suffix(ext)
            dest = (prefix / stem).with_suffix(ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            if source.stat().st_dev == dest.parent.stat().st_dev:
                os.link(source, dest)
            else:
                shutil.copyfile(source, dest)
original(native, prefix, sdk)
allmods = native["modules"].copy()
for mod, data in allmods.items():
    f = prefix.joinpath(*mod.split("."))
    for ext, h in {".lean": data["sourceSHA"], **data["facets"]}.items():
        assert sha(f.with_suffix(ext)) == h, (mod, ext)
old = json.loads(gzip.decompress((here / "api.json.gz").read_bytes()))
order = ["StoredEvidence", "StoredPolicy", "PublicationProjection", "DataRoles", "TrailerTransport",
         "RestoreStored", "StoredOriginal", "StoredFile", "CleanupSource", "GrowingLayout", "SourceLayout", "FirstCandidate"]
receipt = {"native": native["native"], "main": sha(main), "source": native["source"], "clients": {}}
with tempfile.TemporaryDirectory(prefix="aot-choice-proofs-") as tmp:
    up = Path(tmp)
    paths = [up, prefix]
    env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"],
                        "LEAN_PATH": os.pathsep.join(map(str, paths))}
    def run(*argv, **kwargs):
        return subprocess.run(argv, check=True, cwd=up, env=env, **kwargs)
    stage = here.parent.parent / "contract-domain/stored-restore/replay.py"
    runpy.run_path(str(stage))["stage"](up)
    run("patch", "-s", "-p1", "-i", here / "clients/api.patch")
    for n in order:
        src = up / (n + ".lean")
        assert sha(src) == old["bindings"][n]["source"], n
        printed = run(sdk / "lean", "--deps", src, capture_output=True, text=True)
        deps = set()
        for found in map(Path, printed.stdout.splitlines()):
            for root in paths:
                if found.is_relative_to(root):
                    deps.add(".".join(found.relative_to(root).with_suffix("").parts))
                    break
        assert deps == set(old["bindings"][n]["direct"]), n
        traces = up / "opens"
        run("strace", "-qq", "-ff", "-e", "openat", "-o", traces, sdk / "lean",
            "-DwarningAsError=true", "-o", n + ".olean", n + ".lean")
        bound = {ext: sha(src.with_suffix(ext)) for ext in facets if src.with_suffix(ext).is_file()}
        data = {"source": sha(src), "direct": sorted(deps), "physical": len(src.read_text().splitlines()), "facets": bound}
        allmods[n] = data
        opened = observe(traces, up, paths, n, allmods)
        receipt["clients"][n] = data | {"opened": opened}
    for n in ["StoredEvidence", "StoredPolicy", "StoredFile", "StoredOriginal", "FirstCandidate"]:
        run(sdk / "leanchecker", n)
    run(sdk / "lean", "-DwarningAsError=true", here / "ClientAudit.lean")
    owned = run(sdk / "lean", "-DwarningAsError=true", here / "Owned.lean", capture_output=True, text=True)
    assert owned.stdout == (here / "owned.log").read_text()
    run(sdk / "lean", "-DwarningAsError=true", here / "Names.lean")
    for n in ["StoredFile", "FirstCandidate"]:
        cone = closure(allmods, [n])
        print(n, len(cone), sum(allmods[k]["physical"] for k in cone))
    archived = here / "aot-clients.json.gz"
    if archived.exists():
        assert receipt == json.loads(gzip.decompress(archived.read_bytes()))
    if args.receipt:
        args.receipt.write_bytes(gzip.compress(json.dumps(receipt, sort_keys=True).encode(), mtime=0))
