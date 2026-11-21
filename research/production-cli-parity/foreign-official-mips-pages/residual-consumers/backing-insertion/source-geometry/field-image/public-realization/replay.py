"""Rebuild the joined original-source MIPS setter on the recorded field-image tier."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import sys
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", type=Path, required=True)
parser.add_argument("--prepared", type=Path, required=True)
parser.add_argument("--base", type=Path, help="original 678 facets, needed for a flat parent replay")
parser.add_argument("--file", action="store_true", help="verify the file-only result and counted path-origin controls")
parser.add_argument("--mapped", action="store_true", help="also check counted bytes in every rounded mapped PHT view")
parser.add_argument("--rel-demand", action="store_true", help="use the source-qualified main REL successor on the real providers")
parser.add_argument("--joined-meaning", action="store_true", help="join REL admission, carried source proofs and the writer-independent ELF contract")
args = parser.parse_args()
args.rel_demand |= args.joined_meaning
args.file |= args.mapped or args.rel_demand
prefix = args.prepared.resolve()
sdk = args.sdk.resolve() / "bin"
claims = json.loads((here / "results.json").read_text())
pins = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
if args.file:
    pins.update(json.loads(gzip.decompress((here / "bindings-file.json.gz").read_bytes())))
    file_claims = json.loads((here / "file-controls.json").read_text())
if args.mapped:
    pins.update(json.loads((here / "mapped-counted/bindings.json").read_text()))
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
    if args.mapped:
        visit("MappedCases")
        visit("ShadowCounts")
        run(sdk / "leanchecker", "MappedCounted")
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
                    if args.mapped:
                        run(sdk / "lean", "--run", "MappedCases.lean", stage / (stem + "." + suffix), suffix)
    if args.mapped:
        raw = b"$ORIGIN/libs\0X\0"
        image = bytearray((stage / "erased-free.elf.X").read_bytes())
        assert image.find(raw) == 2226 and image.count(raw) == 1
        struct.pack_into("<8I", image, 52 + 10*32, 1, 0x1f00, 0x400f00, 0x400f00, 1, 1, 5, 4096)
        image[4096:8192] = image[:4096]
        for tail, digest in [("X", "0ca4182a255fb26c20a4845e1574092b9150e5f62e7a25701fc97774ed4a3b5f"),
                             ("Y", "29f06d42f6617aa96fb73e1b66611f1c21ae9020acb478b2eef7c2b34dfec34b")]:
            image[4096+2226+13] = ord(tail)
            file = stage / ("shadow-" + tail)
            file.write_bytes(image)
            assert sha(file) == digest
            run(sdk / "lean", "--run", "ShadowCounts.lean", file, tail)
    if args.rel_demand:
        run(sys.executable, here.parent / "version-forward/rel-demand/replay.py",
            "--sdk", sdk.parent, "--prepared", prefix, "--public", stage,
            *(["--base", args.base.resolve()] if args.base else []), *(["--joined-meaning"] if args.joined_meaning else []))
    print(f"Verified {len(built)} project sources and {sum(len(p['direct']) for p in pins.values())} direct imports. "
          "Six source-derived complete setters, two earlier identities and two provider domain refusals reproduced.")
