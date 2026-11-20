"""Compile both readers on the same optimized native toolchain and immutable parent."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("parent", type=Path, help="built 4a467e7f lean directory")
parser.add_argument("candidate", type=Path, help="aae57427 lean source directory")
parser.add_argument("sdk", type=Path, help="Lean 4.29.1 SDK root")
parser.add_argument("output", type=Path, help="fresh benchmark directory")
args = parser.parse_args()
parent, candidate, sdk, output = map(Path.resolve, (args.parent, args.candidate, args.sdk, args.output))
source = Path(__file__).resolve().parent
base = parent / ".lake/build"
output.mkdir()
unchanged = ["Layout", "Basic", "InterpSection", "PathBytes"]
changed = ["ClassView", "ClassPages", "ClassPlacement", "ClassCacheNotes", "StoredNeeded",
           "StoredRunpathReader", "PrintedRunpath"]

def trace(file):
    return shlex.split(json.loads(file.read_text())["log"][0]["message"])[1:]

def run(cmd, **kwargs):
    subprocess.run(cmd, check=True, **kwargs)

def checksum(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

cc_source = base / "ir/Patchelf/Elf/ClassView.c.o.export.trace"
compile_trace = trace(cc_source)
previous_sdk = str(Path(compile_trace[0]).parent.parent)
def relocate(xs):
    return [x.replace(previous_sdk, str(sdk)) for x in xs]

flags = relocate(compile_trace[5:])
assert all(f in flags for f in ["-O3", "-DNDEBUG", "-DLEAN_EXPORTING"])
link = trace(base / "bin/patchelf.trace")
link_flags = relocate(link[link.index("-L"):])
clock = output / "clock.o"
run(["cc", "-O3", "-fPIC", "-I", sdk / "include", "-c", source / "clock.c", "-o", clock])
receipts = {}
for label, project in [("old", parent), ("new", candidate)]:
    build = output / label
    lib = build / "lean"
    lib.mkdir(parents=True)
    # Each new artifact has its own physical destination. Unchanged roots are shared.
    for path in (base / "lib/lean").rglob("*"):
        if path.is_file():
            dest = lib / path.relative_to(base / "lib/lean")
            dest.parent.mkdir(exist_ok=True, parents=True)
            dest.symlink_to(path)
    env = dict(os.environ, LEAN_PATH=str(lib))
    objects = [base / f"ir/Patchelf/Elf/{m}.c.o.export" for m in unchanged]
    for mod in [*changed, "NativePrefix"]:
        harness = mod == "NativePrefix"
        name = mod if harness else "Patchelf/Elf/" + mod
        src = source / "NativePrefix.lean" if harness else project / (name + ".lean")
        cwd = source if harness else project
        obj = lib / (name + ".olean")
        for path in [obj, obj.with_suffix(".ir"), *obj.parent.glob(obj.name + ".*")]:
            if path.is_symlink():
                path.unlink()
        c, native = build / (mod + ".c"), build / (mod + ".o")
        run([sdk / "bin/lean", "-j1", "-DwarningAsError=true", "-o", obj, "-c", c, src],
            cwd=cwd, env=env)
        run([sdk / "bin/clang", "-c", "-o", native, c, *flags])
        objects.append(native)
    exe = build / "bench"
    run([sdk / "bin/clang", "-o", exe, clock, *objects, *link_flags])
    receipts[label] = {"exe": checksum(exe), "objects": {p.name: checksum(p) for p in objects}}
(output / "build.json").write_text(json.dumps(receipts, indent=2) + "\n")
