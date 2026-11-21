"""Replay source-only mixed-package publication over a source-bound Lean 4.29.1 tier."""
import argparse
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
for key in ("repo", "tier", "sdk", "source", "edited"):
    parser.add_argument("--" + key, required=True, type=Path)
parser.add_argument("--selected", action="store_true", help="Use the c326 source/ledger overlay")
parser.add_argument("--audit-built", type=Path, help="Verify, instead of recompiling, an existing source-bound complete research build")
args = parser.parse_args()
here = Path(__file__).resolve().parent
repo, tier, sdk = args.repo.resolve(), args.tier.resolve(), args.sdk.resolve()
table = here/"c326" if args.selected else here
rows = json.loads(gzip.decompress((table/"bindings.json.gz").read_bytes()))
routes = json.loads((here/"sources.json").read_text())
origin = "0db05c0a9"
prefix = "research/production-cli-parity/runpath-runtime-refinement/shadow-provider/mapped-version-need/"
archive = prefix+"production/mapped-objects/qualified/projected-pools/one-key/publication/protected-writes/complete-one-key/sources.tar.gz"

def blob(name):
    return subprocess.check_output(["git", "-C", repo, "show", origin+":"+name])

def digest(source):
    return hashlib.sha256(source.read_bytes()).hexdigest()

with tempfile.TemporaryDirectory(prefix="mixed-package-") as scratch:
    work = Path(scratch).resolve()
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"], LEAN_PATH=str(work),
               MIXED_SOURCE=str(args.source.resolve()), MIXED_EDITED=str(args.edited.resolve()))
    with tarfile.open(fileobj=io.BytesIO(blob(archive))) as kit:
        for name in rows:
            rel = Path(name.replace(".", "/")+".lean")
            f = work/rel
            f.parent.mkdir(parents=True, exist_ok=True)
            route = routes.get(name, "tier")
            if route == "tier":
                for suffix in (".lean",".olean",".olean.private",".olean.server",".ir"):
                    source = (tier/rel).with_suffix(suffix)
                    if source.is_file():
                        f.with_suffix(suffix).symlink_to(source.resolve())
                if name == "Patchelf.Elf.PathRoleRequest" and not f.exists():
                    pin = "c326f2bad" if args.selected else "12b5c9f24"
                    f.write_bytes(subprocess.check_output(
                        ["git", "-C", repo, "show", pin+":lean/"+str(rel)]))
            elif route in ("archive", "patch"):
                f.write_bytes(kit.extractfile(str(rel)).read())
            elif route == "local":
                f.write_bytes((here/"source"/rel).read_bytes())
            else:
                f.write_bytes(blob(route))
    subprocess.run(["patch", "-s", "-p1", "-i", here/"archive.patch"], cwd=work, check=True)
    if args.selected:
        subprocess.run(["patch", "-s", "-p1", "-i", table/"publication.patch"], cwd=work, check=True)
    visited = set()
    def check(name):
        if name in visited:
            return
        visited.add(name)
        row = rows[name]
        for child, value in row["deps"].items():
            assert rows[child]["artifact"] == value, (name, child)
            check(child)
        rel = Path(name.replace(".", "/")+".lean")
        f = work/rel
        assert digest(f) == row["source"], name
        if args.audit_built and not f.with_suffix(".olean").exists():
            donor = args.audit_built.resolve()/rel
            assert digest(donor) == row["source"]
            for suffix in (".olean",".olean.private",".olean.server",".ir"):
                facet = donor.with_suffix(suffix)
                if facet.is_file():
                    if name == "MixedPackage":
                        shutil.copyfile(facet, f.with_suffix(suffix))
                    else:
                        f.with_suffix(suffix).symlink_to(facet.resolve())
        if not f.with_suffix(".olean").exists():
            subprocess.run([sdk/"lean", "-DwarningAsError=true", "-o", rel.with_suffix(".olean"), rel],
                           cwd=work, env=env, check=True)
        assert digest(f.with_suffix(".olean")) == row["artifact"], name
        actual = subprocess.check_output([sdk/"lean", "--deps", rel], cwd=work, env=env, text=True)
        deps = {".".join(Path(x).relative_to(work).with_suffix("").parts)
                for x in actual.splitlines() if Path(x).is_relative_to(work)}
        assert set(row["deps"]) == deps, (name, deps, row["deps"])
    check("MixedPackage")
    assert set(rows) == visited
    subprocess.run([sdk/"leanchecker", "MixedPackage"], cwd=work, env=env, check=True)
    (work/"MixedCases.lean").write_bytes((here/"MixedCases.lean").read_bytes())
    actual = subprocess.check_output([sdk/"lean", "-DwarningAsError=true", "MixedCases.lean"],
                                     cwd=work, env=env, text=True)
    assert actual == (here/"control.log").read_text(), actual
    print(actual, end="")
