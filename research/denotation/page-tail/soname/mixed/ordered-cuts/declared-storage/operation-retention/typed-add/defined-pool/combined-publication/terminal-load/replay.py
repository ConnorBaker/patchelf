"""Run a fresh joined ordinary VM from the previous packet's successful workspace."""

from pathlib import Path
import sys, subprocess as sp, os, json, gzip, shutil, shlex, hashlib

w, base, sdk, repo = map(lambda p: Path(p).resolve(), sys.argv[1:5])
scanner = Path(sys.argv[5]).resolve() if len(sys.argv) == 6 else None
here = Path(__file__).resolve().parent
parent = here.parent
defined = parent.parent
g = (
    defined.parents[1]
    / "original-load-tail/installed-unload/prewrite/combined-49b/suite/strict-alternatives"
)
env = dict(os.environ, LEAN_PATH=str(w / "lib"), PYTHONDONTWRITEBYTECODE="1")
w.mkdir(exist_ok=True)


def py(*args, cwd=w):
    sp.run([sys.executable, "-B", *args], env=env, cwd=cwd, check=True)


py(here / "advance.py", w, base, sdk, repo, here)
for f in ["ffi.so", "MainOnly.lean", "native-note.py", "Overlap.lean"]:
    shutil.copyfile(base / f, w / f)
shutil.copytree(base / "first", w / "first")
cmd = [
    str(sdk / "lean"),
    "--load-dynlib=" + str(w / "ffi.so"),
    "--run",
    str(w / "MainOnly.lean"),
]
tool = w / "vm-case"
tool.write_text("#!/bin/sh\nexec " + shlex.join(cmd) + ' "$@"\n')
tool.chmod(0o755)
py(here / "suites.py", w, repo)
shutil.copyfile(w / "61-cli-program-roles.sh", w / "full61.sh")
(w / "role-cases").mkdir()
py(here / "controls.py", repo, sdk, w, g)
py(g / "extent-room.py", repo, sdk / "lean")
py(parent / "verify-public.py", w, defined, g / "request-residual", sdk)
py(parent / "overlap.py", w, defined, sdk)
commands = w / "commands"
indices = ["12", "36", "37", "40"]
(commands / "cases.json").write_text(
    json.dumps({i: str(commands / (i + "-src")) for i in indices})
)
shutil.copyfile(defined / "role-client.c", commands / "role-client.c")
for i in indices:
    shutil.copyfile(commands / (i + "-dest"), commands / (i + ".public"))
py(defined / "client.py", commands)
py(here / "noop.py", base, w)
if scanner:
    (w / "nix").mkdir()
    py(here / "nix.py", defined / "case61-nix", w, scanner)


def read(f):
    return json.loads((w / f).read_bytes())


expected = json.load(gzip.open(here / "results.json.gz"))
for field in ["suites", "role-cases", "noops"]:
    assert read(field + ".json") == expected[field], field
assert read("bindings.json") == json.loads((here / "bindings.json").read_bytes())
prior = json.load(gzip.open(parent / "results.json.gz"))
for earlier, name in [
    ("overlap", "overlaps"),
    ("residual", "residual"),
    ("installed", "installed"),
]:
    assert read(name + ".json") == prior[earlier], earlier
for i, v in read("commands/clients.json").items():
    for kind, row in v.items():
        for field in [
            "sha",
            "process",
            "exit",
            "loadExit",
            "subjectResolvedInsideRelocatedPackage",
        ]:
            assert row[field] == prior["clients"][i][kind][field]
if scanner:
    assert read("nix/results.json") == expected["nix"]
