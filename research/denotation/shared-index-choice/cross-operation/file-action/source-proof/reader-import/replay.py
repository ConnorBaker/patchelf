"""Rebind both public proof profiles on the authenticated normal product, leaving all inputs untouched."""
import argparse
import gzip
import json
import runpy
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PUBLIC = HERE.parent
OPERANDS = PUBLIC.parent / "validation/word-operands"
base = runpy.run_path(str(PUBLIC / "replay.py"))
word = runpy.run_path(str(OPERANDS / "replay.py"))
original = json.loads(gzip.decompress((PUBLIC / "bindings.json.gz").read_bytes()))["modules"]
path = base["PRIOR"]["module"]
digest = base["digest"]
congr = "Patchelf.Elf.DynamicReadCongr"
roundtrip = "Patchelf.Elf.ByteRoundtrip"
reverse = {"DecodedFrame", "ModeImage", "WordImage", "WordSource", "SourceFile"}


def copy_module(root, destination, name):
    record = original[name]
    for ext, expected in {".lean": record["source"], **record["facets"]}.items():
        f = path(name).with_suffix(ext)
        assert digest(root / f) == expected, f
        (destination / f).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / f, destination / f)


def check_cases(args, up, lo, work):
    expected = json.loads((PUBLIC / "cases.json").read_text())
    work.mkdir()
    if not args.fixtures:
        assert base["cases"](args.sdk, up, lo, work) == expected
        return work / "watch"
    for name, row in expected.items():
        src, out = args.fixtures / name, work / name
        assert digest(src) == row["source"]
        out.write_bytes(b"sentinel")
        run = subprocess.run([args.sdk / "lean", "--run", up / "ProveCase.lean", src, out],
                             env=base["shell"](args.sdk, up, lo), capture_output=True, text=True)
        assert run.returncode == row["exit"] and (run.stdout + run.stderr).strip() == row["message"], name
        assert digest(src) == row["source"]
        assert (out.read_bytes() == b"sentinel" if run.returncode else digest(out) == row["output"]), name
    return args.fixtures / "watch"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sdk", type=Path)
    p.add_argument("--product", required=True, type=Path)
    p.add_argument("--public", type=Path, help="optional parent proof facets for unaffected modules")
    p.add_argument("--fixtures", type=Path, help="optional five original files with parent case hashes")
    args = p.parse_args()
    args.sdk = args.sdk.resolve()
    with TemporaryDirectory(prefix="reader-import-") as temp:
        work = Path(temp)
        lo, up = work / "lib", work / "proof"
        for name in base["BASE"]:
            copy_module(args.product, lo, name)
        base["materialize"](up)
        base["WIRE"]["extras"](lo)
        for name in [*base["EXTRA"], *base["ORDER"]]:
            f = (lo if name in base["EXTRA"] else up) / path(name)
            assert digest(f) == original[name]["source"], name
        for cwd, patch in [(lo / "Patchelf/Elf", "roundtrip.patch"), (up, "frame.patch")]:
            subprocess.run(["patch", "-s", "-p1", "-i", HERE / patch], cwd=cwd, check=True)
        shutil.copyfile(HERE / "DynamicReadCongr.lean", lo / path(congr))
        env = base["shell"](args.sdk, up, lo)

        def compile_(name, cwd):
            f = path(name)
            subprocess.run([args.sdk / "lean", "-j1", "-DwarningAsError=true", "-o", f.with_suffix(".olean"), f],
                           env=env, cwd=cwd, check=True)

        for name in [*base["EXTRA"][:-1], congr, roundtrip, *base["ORDER"]]:
            if args.public and name in base["ORDER"] and name not in reverse:
                copy_module(args.public, up, name)
            else:
                compile_(name, lo if name in [congr, *base["EXTRA"]] else up)

        for label, rebuilt in [("reader", [*base["EXTRA"], congr, *sorted(reverse)]),
                               ("joined", ["WordLanes", "WordSource", "SourceFile"])]:
            if label == "joined":
                word["install"](up)
                for name in rebuilt:
                    compile_(name, up)
            receipt = json.loads((HERE / (label + ".json")).read_text())
            graph = original | receipt["reverse"]
            for name in rebuilt:
                record = graph[name]
                f = (lo if name in [congr, *base["EXTRA"]] else up) / path(name)
                assert digest(f) == record["source"], name
                for ext, sha in record["facets"].items():
                    assert digest(f.with_suffix(ext)) == sha, (name, ext)
                deps = subprocess.check_output([args.sdk / "lean", "--deps", f], env=env, text=True)
                imports = [str(Path(dep).relative_to(prefix).with_suffix("")).replace("/", ".")
                           for dep in deps.splitlines() for prefix in (lo, up) if Path(dep).is_relative_to(prefix)]
                assert sorted(imports) == record["imports"], name
            for roots, (_, want, _, _) in receipt["cones"].items():
                todo, seen = roots.split("+"), set()
                while todo:
                    name = todo.pop()
                    if name not in seen:
                        seen.add(name)
                        todo.extend(graph[name]["imports"])
                assert [len(seen), sum(graph[n]["lines"] for n in seen),
                        sum(len(set(graph[n]["imports"])) for n in seen)] == want
            for module, dep, occurrences in [("Patchelf.Elf.SourceInsertion.AssignedSlice", "StoredNeeded", 3),
                                             ("ExactFramed", "NeededReplacement", 2)]:
                n = next(key for key in graph if key.split(".")[-1] == module.split(".")[-1])
                cwd = lo if n in base["BASE"] else up
                lines = subprocess.check_output([args.sdk / "lean", "--deps", cwd / path(n)], env=env, text=True)
                assert sum(Path(line).stem == dep for line in lines.splitlines()) == occurrences
            subprocess.run([args.sdk / "leanchecker", "--fresh", "SourceFile"], env=env, cwd=up, check=True)
            watch = check_cases(args, up, lo, work / label)
            split = subprocess.check_output([args.sdk / "lean", "--run", OPERANDS / "Split.lean", watch],
                                            env=env, cwd=up, text=True).strip()
            assert split == "split gives same output: " + ('Except.ok ()' if label == "reader"
                                                          else 'Except.error "DYNAMIC operand"'), split
            print(label, receipt["cones"]["Patchelf.Main+SourceFile"][1], split, flush=True)
        subprocess.run([args.sdk / "leanchecker", "--fresh", roundtrip], env=env, cwd=lo, check=True)


if __name__ == "__main__":
    main()
