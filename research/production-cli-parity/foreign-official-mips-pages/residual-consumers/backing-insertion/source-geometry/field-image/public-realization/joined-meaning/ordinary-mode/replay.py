"""Check the selected MIPS dispatch theorem and replay the two native mode requests."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = next(p for p in here.parents if (p / ".git").exists())
project = repo / "research/production-cli-parity"
parser = argparse.ArgumentParser(description=__doc__)
for name in ("sdk", "lib", "fixtures", "editor", "upstream"):
    parser.add_argument("--" + name, type=Path, required=True)
parser.add_argument("--record", action="store_true")
args = parser.parse_args()
digest = lambda b: hashlib.sha256(b).hexdigest()
assert digest(args.editor.read_bytes()) == "721312d363fcaf14ee4215e60a1535a9e5ec9009e22f551b866e51343110fc8b"
assert digest(args.upstream.read_bytes()) == "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
product = json.loads(gzip.decompress((project / "mips-runtime-debug/active-debug-add/adjacent/product.json.gz").read_bytes()))
results = {}

def cells(b):
    # This four-file fixture family is ELF32LE with one PT_DYNAMIC.
    ph = struct.unpack_from("<I", b, 28)[0]
    stride, n = struct.unpack_from("<HH", b, 42)
    po, = [struct.unpack_from("<I", b, ph + i*stride + 4)[0] for i in range(n)
           if struct.unpack_from("<I", b, ph + i*stride)[0] == 2]
    values = {}
    while True:
        tag, value = struct.unpack_from("<II", b, po)
        if tag == 0:
            return values
        if tag in (5, 10, 15, 29):
            assert tag not in values
            values[tag] = [po, value]
        po += 8


with tempfile.TemporaryDirectory(prefix="mips-mode-check-") as td:
    stage = Path(td)
    sdk = args.sdk.resolve() / "bin"
    env = dict(os.environ, LEAN_PATH=f"{stage}:{args.lib.resolve()}", PATH=f"{sdk}:{os.environ['PATH']}")
    def run(*cmd):
        return subprocess.run(cmd, cwd=stage, env=env, check=True, text=True, capture_output=True).stdout.strip()
    old = here.parents[2] / "public-growth/Early.lean"
    early = old.read_text().replace("replaceSlot src text true page none true ≠", "replaceSlot src text force page none true ≠")
    assert early != old.read_text()
    (stage / "ModeEarly.lean").write_text(early)
    modules = ["ModeEarly", "ModeRoute", "OriginalMode", "Effects"]
    ledger = {}
    reachable = set()
    def visit(n):
        if n in reachable:
            return
        reachable.add(n)
        art = args.lib / (n.replace(".", "/") + ".olean")
        assert product[n]["olean"] == digest(art.read_bytes())
        for dep in product[n]["imports"]:
            visit(dep)
    visit("Patchelf.Elf.ClassPathSlot")
    for m in modules:
        src = stage / f"{m}.lean"
        if m != "ModeEarly":
            src.write_bytes((here / src.name).read_bytes())
        run("lean", "-DwarningAsError=true", "-o", m + ".olean", src)
        deps = [Path(s) for s in run("lean", "--deps", src).splitlines()]
        ledger[m] = [digest(src.read_bytes()), digest((stage / (m + ".olean")).read_bytes()),
                     {p.stem:digest(p.read_bytes()) for p in deps if not p.is_relative_to(sdk.parent)},
                     len(src.read_text().splitlines())]
    run("leanchecker", "ModeRoute")
    run("leanchecker", "OriginalMode")
    results["modules"] = ledger
    results["cost"] = [len(reachable) + 3, sum(product[n]["physical"] for n in reachable) +
                       sum(ledger[m][3] for m in modules[:3]), sum(len(product[n]["imports"]) for n in reachable) + 3]
    for name in ("free.elf", "occupied.elf", "provider.elf.prepared", "provider.elf.occupied"):
        file = args.fixtures.resolve() / name
        original = file.read_bytes()
        case = results[name] = {"input":digest(original), "size":len(original), "originalCells":cells(original)}
        for spelling, request in [("long", "/nonexistent:$ORIGIN/libs" if name.endswith(".elf") else "$ORIGIN/libss"),
                                  ("same", "/nonexistent")]:
            obs = {}
            paths = {}
            recipes = [("default", args.editor, []), ("forced", args.editor, ["--force-rpath"])]
            if spelling == "same":
                recipes.append(("upstream", args.upstream, []))
            for mode, exe, flags in recipes:
                dest = stage / (name + "." + spelling + "." + mode)
                run(exe.resolve(), *flags, "--set-rpath", request, "--output", dest, file)
                b = dest.read_bytes()
                effect = run("lean", "--run", here / "Effects.lean", file, request, "15" if mode=="forced" else "29", dest)
                assert effect == f"(source long-request route, ({str(spelling=='long').lower()}, (semantic checks, true)))"
                obs[mode] = {"sha":digest(b), "size":len(b), "cells":cells(b), "effect":effect}
                paths[mode] = dest
            if spelling == "same":
                b = paths["upstream"].read_bytes()
                assert len(b) == len(original) and [i for i,(a,v) in enumerate(zip(b, original)) if a!=v] == [cells(original)[15][0]]
                assert paths["forced"].read_bytes() == original
            else:
                b, c = (paths[k].read_bytes() for k in ("default", "forced"))
                assert len(b)==len(c) and [i for i,(a,v) in enumerate(zip(b,c)) if a!=v]==[cells(b)[29][0]]
            obs["route"] = run("lean", "--run", here / "Routes.lean", file, request, paths["default"], paths["forced"]).splitlines()
            case[spelling] = obs
    results = json.loads(json.dumps(results))
    receipt = here / "results.json"
    if args.record:
        receipt.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n")
    else:
        assert results == json.loads(receipt.read_text())
print("Two kernels, four long-request domain witnesses, 16 selected and four upstream edits verified.")
