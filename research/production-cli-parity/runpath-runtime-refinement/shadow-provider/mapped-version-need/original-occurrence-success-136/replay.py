"""Build both 136f2c8e proof entry points and replay the original-source swap contract."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("product", "sdk", "exe", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    product, sdk, exe, out = (p.resolve() for p in (args.product, args.sdk, args.exe, args.out))
    here = Path(__file__).resolve().parent
    git = ["git", "-C", product, "rev-parse"]
    tree = subprocess.check_output(git + ["HEAD:lean"], text=True).strip()
    require(tree == "18775413dd27d6cbd7b61105ac24f62d44ae6fca", "wrong production Lean source tree")
    out.mkdir(parents=True, exist_ok=False)
    build = out / "build"
    build.mkdir()
    lib = product / "lean/.lake/build/lib/lean"
    cli = product / "lean/.lake/packages/Cli/.lake/build/lib/lean"
    env = {"HOME": os.environ["HOME"], "PATH": str(sdk) + os.pathsep + os.environ["PATH"],
           "LEAN_PATH": os.pathsep.join(map(str, (build, lib, cli)))}
    lean = [sdk / "lean", "-j1", "-DwarningAsError=true", "-DmaxHeartbeats=200000"]
    version = subprocess.check_output([sdk / "lean", "--version"], text=True, env=env).strip()
    require("f72c35b3f637" in version, "wrong Lean SDK")
    # A root named Patchelf shadows the corresponding root in later search directories.
    # Link the prebuilt production artifacts into the fresh module tree for the two Patchelf.Elf research leaves.
    subprocess.run(["cp", "-as", lib / "Patchelf", build / "Patchelf"], check=True)
    cost = json.loads((here / "cost.json").read_text())
    modules, edges = cost["modules"], cost["projectImports"]
    records = {}
    sources = {}
    visiting = set()
    with tarfile.open(here / "sources.tar.gz", "r:gz") as archive:
        def compile_module(name):
            if name in records:
                return
            require(name not in visiting, f"cyclic import {name}")
            visiting.add(name)
            for dep in edges[name]:
                compile_module(dep)
            rel = Path(*name.split("."))
            obj = rel.with_suffix(".olean")
            src = rel.with_suffix(".lean")
            info = modules[name]
            if info["kind"] == "production":
                local = product / "lean" / src
                require(digest(local) == info["sha256"], f"production source mismatch {name}")
                records[name] = {"kind": "production", "source": digest(local), "artifact": digest(lib / obj)}
            else:
                plain = here / "source" / src
                local = build / src
                require(not local.exists() and not (build / obj).exists(), f"research artifact collision {name}")
                local.parent.mkdir(parents=True, exist_ok=True)
                data = plain.read_bytes() if plain.is_file() else archive.extractfile(src.as_posix()).read()
                local.write_bytes(data)
                require(digest(local) == info["sha256"], f"research source mismatch {name}")
                deps = subprocess.check_output([*lean, "--deps", src], cwd=build, env=env, text=True).splitlines()
                bindings = {str(Path(d).resolve()): digest(Path(d)) for d in deps}
                with (out / "build.log").open("a") as log:
                    subprocess.run([*lean, "-o", obj, src], cwd=build, env=env, check=True, stdout=log, stderr=subprocess.STDOUT)
                records[name] = {"kind": "research", "source": digest(local), "artifact": digest(build / obj),
                                 "imports": bindings}
                sources[name] = local
            visiting.remove(name)

        for entry in ("WritePublic136", "ChoiceTrial"):
            compile_module(entry)
    require(set(records) == set(modules), "cost registry contains unchecked modules")
    write_json(out / "compiled.json", records)
    for entry in ("WritePublic136", "ChoiceTrial"):
        with (out / (entry + ".check.log")).open("w") as log:
            subprocess.run([sdk / "leanchecker", "-v", entry], cwd=build, env=env, check=True,
                           stdout=log, stderr=subprocess.STDOUT)
    baseline = here.parent / "original-occurrence-success"
    oracle = json.loads((baseline / "native.json").read_text())["cases"]
    refusals = {
        "operative": "expected two effective original dependency names",
        "zero": "expected two effective original dependency names",
        "version-alias": "symbol or relocation resource conflict",
    }
    results = {}
    for label in ("count-one", "absent", "operative", "zero", "version-alias"):
        case = out / label
        case.mkdir()
        src = case / "input.elf"
        src.write_bytes(gzip.decompress((baseline / "fixtures" / (label + ".elf.gz")).read_bytes()))
        source_hash = digest(src)
        expected_input = ("0e2a379578c5bf11e3e51693561629e1b4c33cb90f1a65c2bed8fb3e978a9d9b"
                          if label == "version-alias" else oracle[label]["source"])
        require(source_hash == expected_input, f"wrong input fixture {label}")
        direct = case / "direct.elf"
        sentinel = b"retained destination sentinel\n"
        direct.write_bytes(sentinel)
        cmd = [*lean, "--run", sources["ChoiceTrial"], src.name, direct.name]
        run = subprocess.run(cmd, cwd=case, env=env, capture_output=True, text=True)
        if label in refusals:
            diagnostic = "uncaught exception: " + refusals[label]
            require(run.returncode == 1 and run.stderr.strip() == diagnostic and direct.read_bytes() == sentinel,
                    f"source refusal mismatch {label}: {run}")
            results[label] = {"source": source_hash, "refusal": diagnostic, "sentinel": digest(direct)}
        else:
            require(run.returncode == 0, f"source-qualified writer {label}: {run.stderr}")
            require(digest(direct) == oracle[label]["public"], f"wrong certified bytes {label}")
            query = case / "Witness.lean"
            query.write_text('import WritePublic136\n#eval VersionWord.Joint.writePublic136 "input.elf" "witness.elf"\n')
            subprocess.run([*lean, query], cwd=case, env=env, check=True)
            require((case / "witness.elf").read_bytes() == direct.read_bytes(), f"process witness mismatch {label}")
            flags = ["--replace-needed", "libchoice.so", "other.so", "--replace-needed", "other.so",
                     "libchoice.so", "--output", "published.elf", "input.elf"]
            native = subprocess.run([exe, *flags], cwd=case, capture_output=True, text=True)
            require(native.returncode == 0, f"compiled process {label}: {native.stderr}")
            require((case / "published.elf").read_bytes() == direct.read_bytes(), f"native byte mismatch {label}")
            results[label] = {"source": source_hash, "public": digest(direct), "whole_public_witness": True}
        require(digest(src) == source_hash, f"input changed {label}")
    report = {"tree": tree, "revision": subprocess.check_output(git + ["HEAD"], text=True).strip(),
              "lean": version, "lean_sha256": digest(sdk / "lean"), "leanchecker_sha256": digest(sdk / "leanchecker"),
              "executable_sha256": digest(exe), "modules": len(records), "fresh_research": len(sources), "cases": results}
    write_json(out / "replay.json", report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
