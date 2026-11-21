"""Rebuild the changed public proof and compare bounded MIPS package edits."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import sys
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--sdk", required=True, type=Path)
parser.add_argument("--prepared", required=True, type=Path)
parser.add_argument("--public", type=Path, help="rebuilt predecessor public tier")
parser.add_argument("--base", type=Path, help="additional original product facets")
parser.add_argument("--record", action="store_true")
parser.add_argument("--joined-meaning", action="store_true", help="verify the equality and independent ELF meaning on this wider domain")
args = parser.parse_args()
here = Path(__file__).resolve().parent
sdk, prepared = args.sdk.resolve(), args.prepared.resolve()
parent = args.public.resolve() if args.public else prepared / "public-guards"
modules = """RelDemand MipsSymbolReader MipsSymbolPlan RoleOriginal RefsOriginal MipsFullVersions
MipsVersionPublication Realize PublicVersion PublicRole PublicFile RelFileCases RelBoundCases""".split()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
historical = here.parents[1] / "public-realization"


def receipt(name, data):
    path = here / name
    encoded = (json.dumps(data, sort_keys=True, indent=2) + "\n").encode()
    if name.endswith(".gz"):
        encoded = gzip.compress(encoded, mtime=0)
    if args.record:
        path.write_bytes(encoded)
    else:
        assert path.read_bytes() == encoded, path


with tempfile.TemporaryDirectory(prefix="mips-version-rel-") as tmp:
    stage = Path(tmp)
    roots = [stage, parent] + [prepared / s for s in ("terminal", "supply", "finish", "election")]
    roots += [prepared, prepared / "impl", prepared / "lib", prepared / "base"]
    if args.base:
        roots.append(args.base.resolve())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, roots)),
               PATH=str(sdk / "bin") + os.pathsep + os.environ["PATH"])

    def run(*cmd):
        return subprocess.run(cmd, cwd=stage, env=env, check=True, capture_output=True, text=True).stdout

    for mod in modules:
        f = mod + ".lean"
        shutil.copyfile(here / f if (here / f).is_file() else parent / f, stage / f)
    subprocess.run(["patch", "-p0", "-i", here / "consumer.patch"], cwd=stage, check=True, capture_output=True)
    for mod in modules:
        run("lean", "-DwarningAsError=true", "-o", mod + ".olean", mod + ".lean")
    for mod in ("RelDemand", "MipsSymbolReader", "MipsFullVersions", "PublicFile"):
        run("leanchecker", mod)

    old = {}
    for name in ("bindings.json.gz", "bindings-file.json.gz"):
        old.update(json.loads(gzip.decompress((historical / name).read_bytes())))
    ledger = {}

    def visit(name):
        if name in ledger:
            return
        rel = Path(*name.split("."))
        artifact = next(d / rel.with_suffix(".olean") for d in roots if (d / rel.with_suffix(".olean")).is_file())
        sources = [artifact.with_suffix(".lean"), prepared / "src" / rel.with_suffix(".lean"),
                   prepared / "lean" / rel.with_suffix(".lean")]
        if name in old and "file" in old[name]:
            repo = next(p for p in here.parents if (p / ".git").exists())
            sources.append(repo / old[name]["file"])
        source = next(p for p in sources if p.is_file())
        deps = {}
        for line in run("lean", "--deps", source).splitlines():
            path = Path(line)
            if path.is_relative_to(sdk):
                continue
            owner = next(d for d in sorted(roots, key=lambda x: -len(x.parts)) if path.is_relative_to(d))
            child = ".".join(path.relative_to(owner).with_suffix("").parts)
            deps[child] = sha(path)
        lines = source.read_text().splitlines()
        ledger[name] = dict(source=sha(source), artifact=sha(artifact), direct=deps,
                            physical=len(lines), nonblank=sum(bool(s.strip()) for s in lines))
        if name not in modules:
            prior = old[name]
            assert all(prior[k] == ledger[name][k] for k in ("source", "artifact", "direct")), name
        for child, digest in deps.items():
            visit(child)
            assert ledger[child]["artifact"] == digest, child

    def cost(graph, name):
        cone = set()

        def walk(n):
            if n not in cone:
                cone.add(n)
                for k in graph[n]["direct"]:
                    walk(k)
        walk(name)
        return [len(cone), sum(graph[n]["physical"] for n in cone), sum(len(graph[n]["direct"]) for n in cone)]

    for name in ("PublicFile", "RelFileCases", "RelBoundCases"):
        visit(name)
    receipt("bindings.json.gz", ledger)
    receipt("cost.json", {name: {"current": cost(ledger, name), "previous": cost(old, name)}
                          for name in ("PublicFile", "MipsVersionPublication", "MipsFullVersions")})

    results = {}
    request = stage / "provider.request"
    request.write_bytes(b"$ORIGIN/libss")
    for label in ("prepared", "occupied"):
        src = prepared / ("provider.elf." + label)
        dst = stage / (label + ".out")
        log = run("lean", "--run", "RelFileCases.lean", src, request, dst)
        assert log.rstrip().endswith("true))") and sha(dst) == sha(parent / (src.name + ".provider"))
        results[label] = [sha(src), sha(dst), log.strip()]
    original = prepared / "provider.elf.prepared"
    for ordinal in (0, 2, 9):
        src = original
        if ordinal:
            data = bytearray(original.read_bytes())
            assert struct.unpack_from("<I", data, 0x4c4)[0] == 3
            struct.pack_into("<I", data, 0x4c4, ordinal * 256 + 3)
            src = stage / ("ordinal-" + str(ordinal))
            src.write_bytes(data)
        rows = run("lean", "--run", "RelBoundCases.lean", src, "716", str(ordinal)).strip()
        dst = stage / ("ordinal-" + str(ordinal) + ".out")
        log = run("lean", "--run", "RelFileCases.lean", src, request, dst)
        results["ordinal-" + str(ordinal)] = [sha(src), sha(dst), rows, log.strip()]
    for label in ("free", "occupied"):
        src = prepared / (label + ".elf")
        log = run("lean", "--run", parent / "FileCases.lean", src, "main", stage / label)
        sums = []
        for mode in ("normal", "X", "Y"):
            out = stage / (label + "." + mode)
            assert sha(out) == sha(parent / (src.name + "." + mode))
            sums.append(sha(out))
        results["executable-" + label] = [sha(src), sums, log.strip()]
    receipt("controls.json", results)
    if args.joined_meaning:
        subprocess.run([sys.executable, historical / "carried-source-reads/replay.py", "--sdk", sdk, "--prepared", prepared,
                        "--public", parent, "--join-rel", stage, *(["--base", args.base.resolve()] if args.base else [])],
                       cwd=stage, env=env, check=True)
print("PublicFile and the three lower kernels passed. All case bytes and role bounds matched.")
