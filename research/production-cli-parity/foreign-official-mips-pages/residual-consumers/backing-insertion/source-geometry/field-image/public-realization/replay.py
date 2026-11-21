"""Rebuild the joined original-source MIPS setter on the recorded field-image tier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--prepared", type=Path, required=True)
parser.add_argument("--base", type=Path, help="original 678 facets, needed for a flat parent replay")
parser.add_argument("--file", action="store_true", help="verify the file-only result and counted path-origin controls")
args = parser.parse_args()
prefix = args.prepared.resolve()
sdk = args.sdk.resolve() / "bin"
claims = json.loads((here / "results.json").read_text())
pins = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
if args.file:
    pins.update(json.loads(gzip.decompress((here / "bindings-file.json.gz").read_bytes())))
    file_claims = json.loads((here / "file-controls.json").read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="mips-original-join-") as temp:
    stage = Path(temp)
    lowers = [prefix / s for s in ("terminal", "supply", "finish", "election", "impl", "lib", "base")]
    if args.base:
        lowers.append(args.base.resolve())
    lowers.append(prefix)
    search = [stage] + [d for d in lowers if d.is_dir()]
    origins = sorted(search, key=lambda d: -len(d.parts))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), PATH=str(sdk) + os.pathsep + os.environ["PATH"])
    def run(*cmd, **kw):
        return subprocess.run(cmd, cwd=stage, env=env, check=True, **kw)
    def select(relative, dirs):
        return next(d / relative for d in dirs if (d / relative).is_file())
    built = set()
    def visit(name):
        if name in built:
            return
        pin = pins[name]
        for dep in pin["direct"]:
            visit(dep)
        rel = Path(*name.split("."))
        if "file" in pin:
            source = stage / rel.with_suffix(".lean")
            data = (repo / pin["file"]).read_bytes()
            if "rewrite" in pin:
                old, new = pin["rewrite"]
                data = data.replace(old.encode(), new.encode(), 1)
            source.write_bytes(data)
            assert sha(source) == pin["source"], name
            deps = run(sdk / "lean", "--deps", source, capture_output=True, text=True)
            hashes = {}
            for path in map(Path, deps.stdout.splitlines()):
                if path.is_relative_to(sdk.parent):
                    continue
                owner = next(d for d in origins if path.is_relative_to(d))
                hashes[".".join(path.relative_to(owner).with_suffix("").parts)] = sha(path)
            assert hashes == pin["direct"], (name, hashes, pin["direct"])
            if pin["artifact"]:
                run(sdk / "lean", "-DwarningAsError=true", "-o", name + ".olean", source)
        else:
            source = select(rel.with_suffix(".lean"), [prefix / "src", prefix / "lean", *lowers])
            assert sha(source) == pin["source"], name
        if pin["artifact"]:
            assert sha(select(rel.with_suffix(".olean"), search)) == pin["artifact"], name
        built.add(name)

    visit("PublicCases")
    if args.file:
        visit("FileCases")
        run(sdk / "leanchecker", "PublicFile")
    for module in ("PublicRole", "Realize", "OriginalFinish", "OriginalRel", "Applicable", "PublicVersion"):
        run(sdk / "leanchecker", module)
    for file, record in claims.items():
        original = prefix / file
        assert sha(original) == record["sourceSha256"]
        result = run(sdk / "lean", "-DwarningAsError=true", "--run", "PublicCases.lean", original, record["case"], stage / file,
                     text=True, capture_output=True)
        assert result.stdout.splitlines() == record["stdout"], (file, result.stdout)
        for suffix, expected in record["outputs"].items():
            out = stage / (file + "." + suffix)
            assert out.stat().st_size == expected["bytes"] and sha(out) == expected["sha256"], (file, suffix)
        if args.file:
            stem = "erased-" + file
            run_file = run(sdk / "lean", "-DwarningAsError=true", "--run", "FileCases.lean", original, record["case"], stage / stem,
                           text=True, capture_output=True)
            assert run_file.stdout.splitlines() == file_claims[file], (file, run_file.stdout)
            if record["case"] == "main":
                for suffix, expected in record["outputs"].items():
                    assert sha(stage / (stem + "." + suffix)) == expected["sha256"]
    print(f"Verified {len(built)} project sources and {sum(len(p['direct']) for p in pins.values())} direct imports. "
          "Six source-derived complete setters, two earlier identities and two provider domain refusals reproduced.")
