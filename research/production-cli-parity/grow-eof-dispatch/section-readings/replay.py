"""Reconstruct the 194 source files and replay the changed compiler graph."""
import argparse
import functools
import graphlib
import gzip
import hashlib
import io
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PRODUCT = "4bc35930cc1f1eb8444ff2638968e3aff8b80a39"
BASE = "02a10c7b779577b7f044dbd0ed34bc453d7084bb"
EXTENT = ("research/production-cli-parity/foreign-official-mips-pages/osabi-path/"
          "nonmips/composed-i386/source-assessment/direct-construction/normal-product/"
          "semantic-stage/unversioned-dso/relative-only")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def load(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def original_statements(git):
    # Recover the original type from Git. Applying the old name must still prove
    # exactly that type, with all original side conditions in scope.
    checks = ["import Patchelf.Elf.GrowEOF", "open Patchelf.Elf", "open Patchelf.Elf.Layout", ""]
    suffixes = set(("sections_name sections_type sections_content findUniqueTypeIdx findIdxByName "
                    "contentAt dynamic dynsym dynstr shstrtab dynamicIdx dynsymIdx dynstrIdx "
                    "interpIdx sections_map_content preserves_valid preserves_loadable "
                    "preserves_dynStrszCoherent produces_spliceRegionsDisjoint").split())
    pattern = r"(?m)^(?:@\[simp\] )?theorem ((?:layoutForEncoding|growEOFWith(?:MainBody|FreshPtLoad(?:Reloc)?)?)_(\w+))\b"
    for mod in ["LayoutEngine", "GrowEOF"]:
        source = git("f6645b382:lean/Patchelf/Elf/"+mod+".lean").decode()
        for match in re.finditer(pattern, source):
            name, suffix = match.groups()
            if suffix not in suffixes:
                continue
            index = match.end()
            # The one optional parameter here has its own default assignment.
            if name == "growEOFWithFreshPtLoadReloc_produces_spliceRegionsDisjoint":
                index = source.index(" := false)", index) + len(" := false)")
            header = source[match.end():source.index(" :=", index)]
            checks.extend(["example"+header+" := by", "  apply "+name+" <;> assumption", ""])
    assert sum(line.startswith("example") for line in checks) == 81
    return "\n".join(checks)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--sdk-bin", type=Path)
    parser.add_argument("--parent", type=Path, help="Verified c48 compiler prefix for unaffected modules")
    parser.add_argument("--f664-main", type=Path, help="Reference compiler prefix for the paired command checks")
    parser.add_argument("--qemu", type=Path, help="qemu-i386-static for the guest comparison")
    parser.add_argument("--loader", type=Path, help="i386 glibc dynamic loader for the guest")
    parser.add_argument("--sources-only", action="store_true", help="Verify recovery without running a compiler")
    args = parser.parse_args()
    repo = args.repo.resolve()
    rows = load(HERE / "bindings.json.gz")
    sources = load(HERE / "sources.json.gz")

    @functools.cache
    def git(spec):
        return subprocess.check_output(["git", "-C", repo, "cat-file", "blob", spec])

    def recover(item):
        if "blob" in item:
            return git(item["blob"])
        body = gzip.decompress(git(item["rev"] + ":" + item["path"]))
        if not item["member"]:
            return body
        with tarfile.open(fileobj=io.BytesIO(body)) as bundle:
            return bundle.extractfile(item["member"]).read()

    parent = json.loads(gzip.decompress(git(BASE + ":" + EXTENT + "/bindings.json.gz")))
    changed = set()
    with tempfile.TemporaryDirectory(prefix="ordered-section-readings-") as tmp:
        work = Path(tmp) / "lean"
        work.mkdir()
        work.parent.joinpath("version").write_bytes(git(PRODUCT + ":version"))
        if not args.sources_only:
            sdk = args.sdk_bin.resolve()
            env = dict(os.environ, LEAN_PATH=str(work), PATH=str(sdk) + ":" + os.environ["PATH"])
            if args.parent:
                prefix = args.parent.resolve()

        def run(*command):
            return subprocess.check_output(command, cwd=work, env=env, text=True)

        for name in graphlib.TopologicalSorter({n: r["direct"] for n, r in rows.items()}).static_order():
            row = rows[name]
            stem = Path(*name.split("."))
            src, obj = stem.with_suffix(".lean"), stem.with_suffix(".olean")
            material = recover(sources[name])
            assert digest(material) == row["source"], name
            (work/src).parent.mkdir(exist_ok=True, parents=True)
            (work/src).write_bytes(material)
            if args.sources_only:
                continue
            if name in {"Patchelf.Elf.LayoutEngine", "Patchelf.Elf.GrowEOF"} or changed.intersection(row["direct"]):
                changed.add(name)
            if name in changed or not args.parent:
                run(sdk/"lean", "-s", "131072", "-DwarningAsError=true", "-o", obj, src)
            else:
                for ext, sha in {".olean": parent[name]["artifact"], **parent[name]["facets"]}.items():
                    donor = prefix/stem.with_suffix(ext)
                    assert digest(donor.read_bytes()) == sha, donor
                    shutil.copyfile(donor, work/stem.with_suffix(ext))
            for ext, sha in {".olean": row["artifact"], **row["facets"]}.items():
                assert digest((work/stem.with_suffix(ext)).read_bytes()) == sha, (name, ext)
            actual = {}
            for dep in map(Path, run(sdk/"lean", "--deps", src).splitlines()):
                if dep.is_relative_to(work):
                    actual[".".join(dep.relative_to(work).with_suffix("").parts)] = digest(dep.read_bytes())
            assert actual == row["direct"], name
        print("Recovered", len(rows), "source files")
        if args.sources_only:
            return
        (work/"Acceptance.lean").write_text(original_statements(git))
        shutil.copyfile(HERE/"Geometry.lean", work/"Geometry.lean")
        for name in ["Acceptance", "Geometry"]:
            run(sdk/"lean", "-DwarningAsError=true", "-o", name+".olean", name+".lean")
        (work/"PriorRel.lean").write_bytes(git(BASE+":"+EXTENT+"/source/PriorRel.lean"))
        run(sdk/"lean", "-DwarningAsError=true", "-o", "PriorRel.olean", "PriorRel.lean")
        print(run(sdk/"leanchecker", "-v", "Patchelf.Elf.GrowEOF", "Patchelf.Elf.LayoutEngine",
                  "Patchelf.Main", "PriorRel", "Qualified", "ImportAcquisition", "GroupedConstruction",
                  "Patchelf.Elf.SourceInsertion.ConstructedPath", "Geometry", "Acceptance"))
        # Compare full types, named binders and the actual simp extension.
        signature_rows = run(sdk/"lean", HERE/"API.lean").splitlines()
        signatures = dict(json.loads(line) for line in signature_rows)
        assert all(signatures.get(n) == entry for n, entry in load(HERE/"api-signatures.json.gz").items())
        if args.f664_main:
            assert args.qemu and args.loader
            root = work.parent
            # The upstream paired runner expects the working prefix to be named "work".
            (root/"work").symlink_to(work.name, target_is_directory=True)
            fixtures = root/"fixtures"
            fixtures.mkdir()
            for name in ["app", "libconsumer.so", "libdep.so"]:
                location = ("research/production-cli-parity/foreign-official-mips-pages/osabi-path/"
                            "nonmips/composed-i386/on-d9e9/retained-names/imports/combined/native/unversioned/")
                (fixtures/name).write_bytes(gzip.decompress(git("72240042d:"+location+name+".gz")))
            (fixtures/"versioned").write_bytes(git("2b4b49d3:tests/no-rpath-prebuild/no-rpath-i386"))
            (fixtures/"absent.py").write_bytes(git(BASE+":"+str(Path(EXTENT).parent/"absent.py")))
            subprocess.run([sys.executable, "absent.py"], cwd=fixtures, check=True)
            for name in ["Read.lean", "OrdinaryCases.lean"]:
                (work/name).write_bytes(git(BASE+":"+EXTENT+"/source/"+name))
            (root/"cases.py").write_bytes(git(BASE+":"+EXTENT+"/cases.py"))
            subprocess.run([sys.executable, root/"cases.py", "--root", root, "--sdk", sdk,
                            "--parent", args.f664_main.resolve(), "--qemu", args.qemu.resolve(),
                            "--loader", args.loader.resolve()], check=True)
            for name, expected in load(HERE/"commands.json.gz").items():
                assert json.loads((root/(name+".json")).read_bytes()) == expected, name
            readings = run(sdk/"lean", "--run", "Read.lean", fixtures/"absent.so", fixtures/"absent.so.true.false.12")
            assert readings == git(BASE+":"+EXTENT+"/reading.log").decode()
        print("Rebuilt", len(changed), "affected modules and checked all selected compiler bindings")

if __name__ == "__main__":
    main()
