"""Replay using an empty workspace containing verified 2607 old/, base.json.gz and prior-native."""

from pathlib import Path
import argparse
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import sys

packet = Path(__file__).resolve().parent
defined = packet.parent
study = defined.parents[1]
suite = study / "original-load-tail/installed-unload/prewrite/combined-49b/suite"
alternatives = suite / "strict-alternatives"
args = argparse.ArgumentParser(description=__doc__)
for arg in ["work", "sdk_bin", "repo", "cli_repo"]:
    args.add_argument(arg, type=lambda p: Path(p).resolve())
opts = args.parse_args()
w, sdk = opts.work, opts.sdk_bin
env = dict(os.environ, LEAN_PATH=str(w / "lib"), PYTHONDONTWRITEBYTECODE="1")


def run(command, outfile=None):
    subprocess.run(command, env=env, check=True, stdout=outfile)


def sha(data):
    return hashlib.sha256(data).hexdigest()


run([sys.executable, packet / "bind.py", w, defined, sdk, opts.repo, opts.cli_repo])
assert (
    sha((w / "prior-native").read_bytes())
    == "9d860196efbcd414150386a64208036e785db3cc9db26f16c30c239bc9de7981"
)
(w / "MainOnly.lean").write_text("import Patchelf.Main\n")
for name in ["Origins.lean", "Refusal.lean", "Overlap.lean", "native-note.py"]:
    shutil.copyfile(packet / name, w / name)
records = json.loads((suite / "first-failures.json").read_text())
for case, row in records.items():
    origin = w / "first" / case / "source"
    origin.parent.mkdir(parents=True, exist_ok=True)
    data = gzip.decompress((suite / (case + ".elf.gz")).read_bytes())
    assert sha(data) == row["source"]
    origin.write_bytes(data)
with (w / "suites.log").open("w") as log:
    run(
        [
            sys.executable,
            packet / "suites.py",
            alternatives / "later-scripts.py",
            opts.repo,
            sdk,
            w,
            w / "prior-native",
        ],
        log,
    )
run(
    [
        sys.executable,
        packet / "verify-public.py",
        w,
        defined,
        alternatives / "request-residual",
        sdk,
    ]
)
run([sys.executable, packet / "overlap.py", w, defined, sdk])
with (w / "origins.txt").open("w") as log:
    run(
        [
            sdk / "lean",
            "--run",
            w / "Origins.lean",
            w / "first/61-cli-program-roles/source",
        ],
        log,
    )
run([sys.executable, packet / "boundary.py", w, sdk])
commands = w / "commands"
indices = ["12", "36", "37", "40"]
(commands / "cases.json").write_text(
    json.dumps({i: str(commands / (i + "-src")) for i in indices})
)
shutil.copyfile(defined / "role-client.c", commands / "role-client.c")
for i in indices:
    shutil.copyfile(commands / (i + "-dest"), commands / (i + ".public"))
run([sys.executable, defined / "client.py", commands])
assert json.loads((w / "receipt.json").read_bytes()) == json.loads(
    (packet / "bindings.json").read_bytes()
)
expected = json.load(gzip.open(packet / "results.json.gz"))
for field, name in [
    ("overlap", "overlaps.json"),
    ("residual", "residual.json"),
    ("boundary", "boundary.json"),
    ("installed", "installed.json"),
]:
    assert json.loads((w / name).read_bytes()) == expected[field], field
assert (w / "origins.txt").read_text().splitlines() == expected["origins"]
assert (w / "suites.log").read_text().splitlines() == expected["suites"]
clients = json.loads((commands / "clients.json").read_bytes())
for i in indices:
    for variant in ["src", "candidate"]:
        for key in [
            "sha",
            "process",
            "exit",
            "loadExit",
            "subjectResolvedInsideRelocatedPackage",
        ]:
            assert clients[i][variant][key] == expected["clients"][i][variant][key]
