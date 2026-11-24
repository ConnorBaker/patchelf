"""Rebuild the measured comparison on GNU/Linux AArch64 with GNU bfd and the pinned Lean SDK."""

import argparse
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
p = argparse.ArgumentParser()
p.add_argument("sdk_bin", type=Path)
p.add_argument("batteries", type=Path, help="Batteries checkout at 4af7237d146261353907b06a01b6f3fc06cfa067")
args = p.parse_args()
assert (
    subprocess.check_output(["git", "-C", args.batteries, "rev-parse", "HEAD"], text=True).strip()
    == "4af7237d146261353907b06a01b6f3fc06cfa067"
)
env = dict(
    os.environ, PATH=str(args.sdk_bin.resolve()) + ":" + os.environ["PATH"], PYTHONDONTWRITEBYTECODE="1"
)
pin = "a4d63af4339ca7c957d87c270c9964f266a4b0d9"
fixture_pin = "2b4b49d36b62690860414dd127f567be4f1f3208"


def run(*cmd, cwd, extra=None, output=None):
    subprocess.run(cmd, cwd=cwd, env=env | (extra or {}), stdout=output, check=True)


with TemporaryDirectory(prefix="elf-relocation-meaning-") as tmp:
    d = Path(tmp)
    for file in ["Probe.lean", "TagMeaning.lean"]:
        shutil.copyfile(here / file, d / file)
    (d / "inputs").mkdir()
    names = subprocess.check_output(
        ["git", "-C", repo, "ls-tree", "-r", "--name-only", fixture_pin, "tests/no-rpath-prebuild"], text=True
    ).splitlines()
    for name in names:
        (d / "inputs" / Path(name).name).write_bytes(
            subprocess.check_output(["git", "-C", repo, "show", f"{fixture_pin}:{name}"])
        )
    files = subprocess.check_output(["git", "-C", repo, "archive", pin, "editor"])
    for name, patch in [("base", None), ("class", "classifier"), ("width", "width"), ("proposed", "index")]:
        root = d / name
        with tarfile.open(fileobj=io.BytesIO(files)) as tar:
            tar.extractall(root, filter="data")
        editor = root / "editor"
        if patch:
            run("patch", "-p1", "--fuzz=0", "-i", here / (patch + ".patch"), cwd=root)
        run("lake", "build", "patchelf", cwd=editor)
        if name == "class":
            shutil.copy2(editor / ".lake/build/bin/patchelf", d / "classifier")
    proofs = d / "proposed/editor/proofs"
    packages = proofs / ".lake/packages"
    packages.mkdir(parents=True, exist_ok=True)
    shutil.copytree(args.batteries.resolve(), packages / "batteries", symlinks=True)
    run("lake", "build", "Audit", cwd=proofs)
    run("lake", "env", "leanchecker", "--fresh", "Audit", cwd=proofs)

    def paths(*entries):
        return {"LEAN_PATH": os.pathsep.join(map(str, entries))}

    paths_by_build = lambda name: d / name / "editor/.lake/build/lib/lean"
    for name in ["base", "class", "width", "proposed"]:
        with (d / (name + ".trace")).open("wb") as output:
            run(
                "lean",
                "-DwarningAsError=true",
                "--run",
                "Probe.lean",
                *sorted(Path("inputs") / Path(n).name for n in names),
                cwd=d,
                extra=paths(paths_by_build(name), packages / "batteries/.lake/build/lib/lean"),
                output=output,
            )
        assert (
            hashlib.sha256((d / (name + ".trace")).read_bytes()).hexdigest()
            == "3fa0b3671ddb647208677cbf121d706116809d909a6b9ae16a56616ea96c2d8b"
        )
    run(sys.executable, here / "correspondence.py", d, cwd=d)
    run("lean", "-DwarningAsError=true", "-o", "TagMeaning.olean", "TagMeaning.lean", cwd=d)
    for module in ["Equation", "Width"]:
        run(
            "lean",
            "-DwarningAsError=true",
            "-o",
            module + ".olean",
            module + ".lean",
            cwd=d,
            extra=paths(d, paths_by_build("base")),
        )
        run("leanchecker", "--fresh", module, cwd=d, extra=paths(d, paths_by_build("base")))
    run(sys.executable, here / "compare.py", repo, d, cwd=d)
    run(sys.executable, here / "cpu.py", d, cwd=d)
    print(json.dumps(json.loads((d / "cpu.json").read_text()), indent=2))
