"""Replay the reader comparison and source-qualified ImageCLI on a coherent f8 parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for key in ("sdk", "product", "out"):
    parser.add_argument("--" + key, required=True, type=Path)
parser.add_argument("--verified", type=Path, help="Reuse already verified successor artifacts up to ImageCLI")
parser.add_argument("--case", nargs=3, action="append", metavar=("ORIGINAL", "REQUEST", "EXPECTED"))
a = parser.parse_args()
sdk, product, out = [p.resolve() for p in (a.sdk, a.product, a.out)]
here = Path(__file__).resolve().parent
src, lib = out / "lean", out / "lib"
out.mkdir(exist_ok=False)
src.mkdir()
lib.mkdir()
env = {**os.environ, "PATH": str(sdk / "bin") + ":" + os.environ["PATH"], "LEAN_PATH": str(lib)}
cat = json.loads(gzip.decompress((here / "catalogue.json.gz").read_bytes()))
retained = json.loads(gzip.decompress((here / "sources.json.gz").read_bytes()))
modules = cat["modules"]
cli = product / ".lake/packages/Cli"
(out / "version").write_bytes((product.parent / "version").read_bytes())
def sha(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()
for name in cat["topological"]:
    r = modules[name]
    rel = Path(*name.split(".")).with_suffix(".lean")
    f = src / rel
    f.parent.mkdir(parents=True, exist_ok=True)
    dest = (lib / rel).with_suffix(".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    if r["category"] == "research":
        f.write_bytes((here / "source" / rel).read_bytes() if (here / "source" / rel).exists() else retained[str(rel)].encode())
        donor = None
    else:
        root = cli if r["category"] == "cli" else product
        f.write_bytes((root / rel).read_bytes())
        donor = root / ".lake/build/lib/lean" if name not in cat["reverse"] else None
    assert sha(f) == r["sourceSha"], f
    if a.verified and name != "ImageCLI":
        donor = a.verified.resolve()
    deps = subprocess.check_output(["lean", "--deps", rel], cwd=src, env=env, text=True).splitlines()
    actual = {str(Path(x).relative_to(sdk)): sha(Path(x)) for x in deps if Path(x).is_relative_to(sdk)}
    assert actual == r["sdk"], name
    assert {'.'.join(Path(x).relative_to(lib).with_suffix('').parts) for x in deps if Path(x).is_relative_to(lib)} == set(r["direct"]), name
    if donor:
        for suffix in r["facets"]:
            dest.with_suffix(suffix).symlink_to((donor / rel).with_suffix(suffix))
    else:
        subprocess.run(["lean", "-DwarningAsError=true", "-o", dest, rel], cwd=src, env=env, check=True)
    for suffix, expected in r["facets"].items():
        assert sha(dest.with_suffix(suffix)) == expected, name
comparison = (here / "source/ReaderComparison.lean").read_text()
old = subprocess.check_output(["git", "show", "f8fa943310f877a8752c96dbe7a520b27d9ce32e:lean/Patchelf/Elf/PathSymbolNames.lean"],
                              cwd=product, text=True)
assert old[old.index("def pathNameSource "):old.index("def pathNameRoles ")].replace("def pathNameSource ", "private def original ").strip() in comparison
(src / "ReaderComparison.lean").write_text(comparison)
subprocess.run(["lean", "-DwarningAsError=true", "-o", lib / "ReaderComparison.olean", "ReaderComparison.lean"], cwd=src, env=env, check=True)
subprocess.run(["leanchecker", "ImageCLI", "ReaderComparison"], cwd=lib, env=env, check=True)
for case in a.case or []:
    subprocess.run(["lean", "--run", "ImageCLI.lean", *case], cwd=src, env=env, check=True)
print(f"{len(modules)} source and compiler bindings verified")
