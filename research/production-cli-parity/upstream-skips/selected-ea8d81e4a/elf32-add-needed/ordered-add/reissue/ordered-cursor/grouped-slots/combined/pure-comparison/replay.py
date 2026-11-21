"""Replay using the compiled ceeccc32e public roster and Lean 4.29.1."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile

here = Path(__file__).resolve().parent
lower, lean = map(lambda arg: Path(arg).resolve(), sys.argv[1:])
record = json.loads(gzip.decompress((here / "results.json.gz").read_bytes()))
parents = json.loads(gzip.decompress((here.parent / "combo-public.gz").read_bytes()))
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    (root / "lower").symlink_to(lower)
    with tarfile.open(here / "sources.tar.gz") as tar:
        tar.extractall(root / "cases", filter="data")
    for name, digest in record["inputs"].items():
        assert sha(root / "cases" / name) == digest
    manifest = root / "manifest"
    manifest.write_text("".join("\t".join([str(root / "cases" / f), key, *args]) + "\n"
                                for f, key, *args in record["commands"]))
    dest = root / "candidate"
    flags = Path("Patchelf/CLI/Flags.lean")
    (dest / flags).parent.mkdir(parents=True)
    (dest / flags).write_bytes((lower / flags).read_bytes())
    subprocess.run(["patch", "-p1", "-i", here / "normal.patch"], cwd=dest, check=True)
    for name, fields in parents.items():
        stem = Path(*name.split("."))
        for ext, digest in {".lean": fields["source"], **fields["facets"]}.items():
            rel = Path(str(stem) + ext)
            src = lower / rel
            assert sha(src) == digest, str(rel)
            if name == "Patchelf.CLI.Flags" or (name == "Patchelf.Main" and ext != ".lean"):
                continue
            target = dest / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            if name == "Patchelf.Main":
                target.write_bytes(src.read_bytes())
            else:
                target.symlink_to(src)
    (root / "version").write_text("0.19.3\n")
    for module in ["Patchelf/CLI/Flags", "Patchelf/Main"]:
        subprocess.run([lean, "-DwarningAsError=true", "-o", module + ".olean", module + ".lean"],
                       cwd=dest, env=dict(os.environ, LEAN_PATH=str(dest)), check=True)
    for label in ["lower", "candidate"]:
        folder = root / ("out-" + label)
        folder.mkdir()
        for _, key, *_ in record["commands"]:
            (folder / key).write_bytes(b"SENTINEL")
        proc = subprocess.run([lean, here / "Batch.lean"], check=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True,
                              env=dict(os.environ, LEAN_PATH=str(root / label),
                                       COMPARISON_OUTPUT=str(folder), COMPARISON_MANIFEST=str(manifest)))
        actual = {}
        for line in proc.stdout.splitlines():
            if line.startswith("CASE "):
                key = line[5:]
                actual[key] = dict(message="")
            elif line.startswith("patchelf:"):
                actual[key]["message"] = line
            elif line.startswith("STATUS "):
                actual[key].update(status=int(line[7:]), sha256=sha(folder / key))
        assert actual == record[label], label
    names = list(record["certified"])
    subprocess.run([lean, "--run", here / "Second.lean", *[root / "cases" / f for f in names]],
                   env=dict(os.environ, LEAN_PATH=str(lower)), check=True)
    for name in names:
        assert sha(root / "cases" / (name + ".cert")) == record["certified"][name]
    print("Passed 72 paired actual command comparisons and both object-source certificates.")
