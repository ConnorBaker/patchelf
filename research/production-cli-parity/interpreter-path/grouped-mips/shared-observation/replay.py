"""Verify from the frozen library+CLI facets and a matching native comparator."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

packet = Path(__file__).resolve().parent
repo, project, cli, sdk, native = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
lean = sdk / "bin/lean"
baseline = "b53bb498"
original = "research/production-cli-parity/interpreter-path/foreign-load-tail/fitting-publication/Original.lean"

def git(path, commit=baseline):
    return subprocess.check_output(["git", "show", commit + ":" + path], cwd=repo)

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert digest(native.read_bytes()) == "80c78373bd30beb057f526b3171641e211ccaca25ab2ab486c62e6e9388c43b1"
with TemporaryDirectory(prefix="interpreter-comparison-") as tmp:
    work = Path(tmp)
    env = {**os.environ, "PATH": str(sdk / "bin") + ":" + os.environ["PATH"],
           "LEAN_PATH": str(work / "lib"), "PYTHONDONTWRITEBYTECODE": "1"}
    def run(*cmd, **kwargs):
        subprocess.run(cmd, cwd=work, env=env, check=True, **kwargs)

    bound = json.loads(gzip.decompress((packet / "parents.json.gz").read_bytes()))
    warm = os.environ.get("VERIFIED_SELECTED") == "1"
    evidence = json.loads(gzip.decompress((packet / "selected.json.gz").read_bytes()))
    for name, (original_hash, facets) in bound.items():
        rel = Path(*name.split("."))
        source = work / "lean" / rel.with_suffix(".lean")
        source.parent.mkdir(parents=True, exist_ok=True)
        external = name.startswith("Cli.")
        data = (cli / rel.with_suffix(".lean")).read_bytes() if external else git("lean/" + str(rel) + ".lean")
        assert digest(data) == original_hash, name
        source.write_bytes(data)
        for ext, hash_ in (evidence[name][1] if warm else facets).items():
            artifact = (cli if external else project) / ".lake/build/lib/lean" / rel.with_suffix(ext)
            assert digest(artifact.read_bytes()) == hash_, artifact
            dest = work / "lib" / rel.with_suffix(ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(artifact, dest)
    src = work / "lean"
    (src / "Patchelf/Main.lean").write_bytes(git("lean/Patchelf/Main.lean"))
    (work / original).parent.mkdir(parents=True, exist_ok=True)
    (work / original).write_bytes(git(original, "155483079"))
    run("git", "apply", packet / "product.patch", packet / "original-proof.patch")
    built = {}
    def compile_module(name):
        if name in built:
            return built[name]
        rel = Path(*name.split("."))
        source = src / rel.with_suffix(".lean")
        data = source.read_bytes()
        deps = re.findall(rb"^(?:(?:public|private|meta) )*import (?:all )?([\w.]+)", data, re.M)
        affected = any([compile_module(dep.decode()) for dep in deps if dep.decode() in bound])
        if affected or name not in bound or digest(data) != bound[name][0]:
            assert digest(data) == evidence[name][0], source
            if warm and name == "Patchelf.Main":
                for ext, hash_ in evidence[name][1].items():
                    artifact = project / ".lake/build/lib/lean" / rel.with_suffix(ext)
                    assert digest(artifact.read_bytes()) == hash_, artifact
                    shutil.copyfile(artifact, work / "lib" / rel.with_suffix(ext))
            elif not warm:
                run(lean, "-DwarningAsError=true", "-R", src, "-o", work / "lib" / rel.with_suffix(".olean"), source)
            affected = True
        built[name] = affected
        return affected
    compile_module("Patchelf.Main")
    for source in [packet / "Comparison.lean", work / original]:
        run(lean, "-DwarningAsError=true", "-R", source.parent, "-o",
            work / "lib" / (source.stem + ".olean"), source)
        run(sdk / "bin/leanchecker", source.stem)
    run(lean, "-R", src, "-c", "args.c", src / "Patchelf/CLI/FlagArgs.lean")
    generated = (work / "args.c").read_text()
    wrapper = re.search(r"LEAN_EXPORT lean_object\* l_Patchelf_CLI_readArgumentFile___boxed\([^;{]*\) \{.*?\n\}\n\}", generated, re.S)
    assert wrapper, "missing Lean-generated operand-file FFI wrapper"
    (work / "vm.c").write_bytes(git("lean/ffi/posix.c") + b"\n" + wrapper[0].encode() + b"\n")
    run("cc", "-shared", "-fPIC", "-I", sdk / "include", "vm.c", "-o", "posix.so")
    (work / "native").symlink_to(native)
    fixture = "research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/source.gz"
    (work / "source").write_bytes(gzip.decompress(git(fixture, "471decca")))
    shutil.copyfile(packet / "Batch.lean", work / "Batch.lean")
    run(sys.executable, packet / "check.py", work, repo, sdk / "bin")
    results = json.loads((work / "case-results.json").read_bytes())
    assert results == json.loads((packet / "results.json").read_bytes())
