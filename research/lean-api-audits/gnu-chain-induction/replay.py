"""Replay the two proof alternatives on a verified parent of the GNU RUNPATH caller."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ("repo", "lake", "mathlib", "parent", "out"):
    parser.add_argument(f"--{name}", type=Path, required=True)
args = parser.parse_args()
root = args.repo.resolve()
here = Path(__file__).resolve().parent
base = root / "research/dynamic-path-window/insertion/placement/comparison"
req, setter = base / "package-version-requirements", base / "package-version-runpath"
manifest = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
out = args.out.resolve()
out.mkdir(parents=True, exist_ok=False)
for name, digest in manifest["parent"].items():
    assert sha(args.parent / f"{name}.olean") == digest, name
for variant in ("cases", "rcases"):
    work = out / variant
    work.mkdir()
    env = {k: os.environ[k] for k in ("HOME", "PATH", "LANG", "LC_ALL") if k in os.environ}
    for module in manifest["parent"]:
        (work / f"{module}.olean").symlink_to((args.parent / f"{module}.olean").resolve())
    env["LEAN_PATH"] = str(work)
    def lean(*options):
        return subprocess.run([args.lake.resolve(), "env", "lean", *options], cwd=args.mathlib,
                              env=env, capture_output=True, text=True, check=True)
    for name in manifest["order"]:
        file = work / f"{name}.lean"
        source = req / file.name
        shutil.copyfile(source if source.exists() else setter / file.name, file)
        if name == "VersionChainFrame":
            subprocess.run(["patch", file, here / f"{variant}.patch"], check=True)
        row = manifest[variant][name]
        assert sha(file) == row["source"], name
        artifact = file.with_suffix(".olean")
        project = {p.stem: sha(p) for text in lean("--deps", "-R", work, file).stdout.splitlines()
                   if (p := Path(text)).parent == work}
        assert project == row["imports"], name
        result = lean("-DwarningAsError=true", "-DmaxHeartbeats=200000", "-R", work,
                      "-o", artifact, file)
        assert "warning:" not in result.stdout + result.stderr and sha(artifact) == row["artifact"], name
    second = work / "OtherActualInduction.lean"
    join = work / "ImportActual.lean"
    for file in (second, join):
        shutil.copyfile(here / file.name, file)
    lean("-DwarningAsError=true", "-R", work, "-o", second.with_suffix(".olean"), second)
    lean("-DwarningAsError=true", "-R", work, join)
    controls = subprocess.run(["python3", req / "public-cases.py", "--mathlib", args.mathlib,
                               "--lake", args.lake, "--imports", work, "--source",
                               work / "PackageVersionMain.lean", "--out", work / "controls"],
                              check=True, capture_output=True, text=True)
    assert json.loads(controls.stdout) == json.loads((req / "public-controls.json").read_text())
    # Each source varies one wire field in an otherwise identical installed fixture.
    data = Path("/usr/bin/apt").read_bytes()
    assert hashlib.sha256(data).hexdigest() == json.loads(controls.stdout)["apt"]["input"]
    sections = struct.unpack_from("<Q", data, 40)[0]
    stride, count = struct.unpack_from("<HH", data, 58)
    offset = next(struct.unpack_from("<Q", data, sections + i*stride + 24)[0] for i in range(count)
                  if struct.unpack_from("<I", data, sections + i*stride + 4)[0] == 0x6ffffffe)
    for link, reason in ((0, "declared count disagrees with complete version chain"),
                         (0xffffffff, "relative version link leaves current window")):
        mutated = bytearray(data)
        struct.pack_into("<I", mutated, offset + 12, link)
        src = work / f"verneed-{link}.elf"
        src.write_bytes(mutated)
        trial = subprocess.run([args.lake.resolve(), "env", "lean", "--run",
                                work/"PackageVersionMain.lean", "read", src], cwd=args.mathlib,
                               env=env, capture_output=True, text=True)
        assert trial.returncode != 0 and reason in trial.stderr
    print(f"{variant}: all compiler bindings, public controls and malformed-chain reads match")
