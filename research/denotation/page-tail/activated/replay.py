"""Rebuild the pinned Lean caller, then execute the geometry and package checks."""
import argparse
import gzip
import hashlib
import json
import importlib.util
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
PRODUCT = "ce630dc93ff1eea23be3f0be1dc106ce312ec081"
TEST = "70524337cd96d61cdbe7a3252bd36690d098bd84"
BASE = "e464177c073e47266f97b71b8ed4e8a1efbe2530"


def run(args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--sdk", type=Path, required=True, help="pinned SDK bin directory")
    ap.add_argument("--lib", type=Path, help="prebuilt flat proof prefix for the exact candidate")
    ap.add_argument("--cli", type=Path, help="local lean4-cli checkout (cold build)")
    ap.add_argument("--geometry-only", action="store_true", help="omit native package command")
    args = ap.parse_args()
    sdk = args.sdk.resolve()
    repo = Path(run(["git", "rev-parse", "--show-toplevel"], cwd=HERE,
                    capture_output=True, text=True).stdout.strip())
    ledger, = repo.glob("research/**/product-e464-native/main.json.gz")
    native = json.loads(gzip.decompress(ledger.read_bytes()))
    assert native["source"] == BASE
    assert sha((sdk/"lean").read_bytes()) == native["sdk"]["lean"]

    def blob(rev, path):
        return run(["git", "show", f"{rev}:{path}"], cwd=repo, capture_output=True).stdout

    with tempfile.TemporaryDirectory(prefix="patchelf-activated-") as tmp:
        work = Path(tmp)
        lib = args.lib.resolve() if args.lib else work/"lib"
        if not args.lib:
            lib.mkdir()
            (work/"version").write_bytes(blob(PRODUCT, "version"))
        env = dict(os.environ, PATH=str(sdk)+":"+os.environ["PATH"], LEAN_PATH=str(lib))
        rows = native["modules"]
        frozen = json.loads(gzip.decompress((HERE/"bindings.json.gz").read_bytes()))
        done = set()

        def build(name):
            if name in done:
                return
            row = rows[name]
            for dep in row["direct"]:
                build(dep)
            relative = Path(*name.split(".")).with_suffix(".lean")
            src = lib/relative
            if name.startswith("Cli."):
                if args.lib:
                    data = src.read_bytes()
                elif args.cli:
                    data = (args.cli/relative).read_bytes()
                else:
                    url = f"https://raw.githubusercontent.com/leanprover/lean4-cli/{native['Cli']}/{relative}"
                    with urlopen(url, timeout=30) as response:
                        data = response.read()
                assert sha(data) == row["sourceSHA"], name
            else:
                data = blob(PRODUCT, f"lean/{relative}")
            assert sha(data) == frozen[name]["source"], name
            if args.lib:
                assert src.read_bytes() == data, name
                for ext, expected in frozen[name]["facets"].items():
                    assert sha(src.with_suffix(ext).read_bytes()) == expected, (name, ext)
            else:
                src.parent.mkdir(parents=True, exist_ok=True)
                src.write_bytes(data)
                run(["lean", "-DwarningAsError=true", "-o", src.with_suffix(".olean"), src], cwd=lib, env=env)
            done.add(name)

        build("Patchelf.Main")
        assert len(done) == 146
        run(["leanchecker", "Patchelf.Main"], cwd=lib, env=env)
        env["LEAN_PATH"] = str(work)+":"+str(lib)
        for mod in ("Geometry", "CommonPages", "ActiveProbe", "Run"):
            path = work/f"{mod}.lean"
            shutil.copy2(HERE/path.name, path)
            run(["lean", "-DwarningAsError=true", "-o", path.with_suffix(".olean"), path], cwd=work, env=env)
            run(["leanchecker", mod], cwd=work, env=env)
        if args.geometry_only:
            return
        test = work/"test"
        test.mkdir()
        for file in ("grow.py", "probe.s", "dynamic.ld"):
            (test/file).write_bytes(blob(TEST, f"lean/tests/fixtures/page-tail/{file}"))
        editor = work/"editor"
        editor.write_text("#!/bin/sh\nexec lean --run "+shlex.quote(str(work/"Run.lean"))+" \"$@\"\n")
        editor.chmod(0o755)
        env["PATCHELF_BIN"] = str(editor)
        run(["python3", "-B", test/"grow.py"], cwd=work, env=env)
        spec = importlib.util.spec_from_file_location("fixture", test/"grow.py")
        fixture = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(fixture)
        source = work/"original"
        data, _ = fixture.build(work, "/original/long", "libsample.so")
        source.write_bytes(data)
        source.chmod(0o755)
        destination = work/"output"
        run([editor, "--force-rpath", "--set-rpath", fixture.TEXT, "--output", destination, source], env=env)
        assert sha(destination.read_bytes()) == "c6f082424d618d1ae71f2bc31b1ffca1b97f69f75065fc2c67bf18d15b8b7385"
        for offset, expected in [(None, "check=true"), (2048, "check refused: initial object data changed")]:
            if offset is not None:
                damaged = bytearray(destination.read_bytes())
                damaged[offset] = 0
                destination.write_bytes(damaged)
            check = run(["lean", "--run", work/"ActiveProbe.lean", "--check", source, fixture.TEXT, destination],
                        cwd=work, env=env, capture_output=True, text=True)
            assert check.stdout.strip() == expected, check.stdout
        common = work/"common"
        run(["python3", HERE/"common-pages.py", source, common], cwd=work, env=env)
        roles = run(["lean", "--run", work/"CommonPages.lean", common], cwd=work, env=env,
                    capture_output=True, text=True)
        assert roles.stdout.splitlines() == ["main: runtime program table has conflicting page backing",
                                            "opened: [(4096, 1)]", "both: [(4096, 2)]"]



if __name__ == "__main__":
    main()
