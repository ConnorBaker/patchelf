"""Replay against the source-bound 39196b7d interpreter used by osabi-path/candidate."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", here, "rev-parse", "--show-toplevel"], text=True).strip())
lean, libraries = (Path(t).resolve() for t in sys.argv[1:])
digest = lambda data: hashlib.sha256(data).hexdigest()
flags = subprocess.check_output(["git", "-C", repo, "show", "39196b7d:lean/Patchelf/CLI/Flags.lean"], text=True)
gate = flags.split("def mipsOsAbiPath ", 1)[1].split("  let out ← IO.ofExcept do\n", 1)[1].split("    return out\n", 1)[0]
assert "".join(line[2:] for line in gate.splitlines(keepends=True)) in (here / "Probe.lean").read_text()
for module, spec in json.load(gzip.open(here.parents[1] / "candidate/bindings.json.gz")).items():
    path = libraries.joinpath(*module.split("."))
    assert digest(path.with_suffix(".olean").read_bytes()) == spec["artifact"], module
    for suffix, sha in spec["facets"].items():
        assert digest(Path(str(path) + suffix).read_bytes()) == sha, (module, suffix)

with tempfile.TemporaryDirectory() as directory:
    stage = Path(directory)
    source = here.parents[2] / "mode-only/native-799efe3a/fixtures/free.elf.gz"
    fixtures = subprocess.check_output([sys.executable, here / "fixtures.py", source, stage], text=True)
    assert fixtures == (here / "fixtures.txt").read_text()
    report = subprocess.check_output([lean, "-DwarningAsError=true", here / "Probe.lean"],
        env=dict(os.environ, LEAN_PATH=str(libraries), OWNER_PROBE=directory), text=True)
    assert report == (here / "probe.log").read_text()
    out = (stage / "actual").read_bytes()
    before = (stage / "before").read_bytes()
    assert len(out) == len(before) and [i for i, (a,b) in enumerate(zip(out,before)) if a != b] == [7,556]
    assert digest(out) == "bb1ef15b4ae472a08f3725bb84604b712e79b66568828b31175129c4b622df7c"
    def symbols(name):
        rows = subprocess.check_output(["readelf", "-sW", stage / name], text=True).splitlines()
        return [(r[0], r[1], r[6], r[7]) for row in rows if (r := row.split()) and r[0] in ("50:", "53:")]
    old = symbols("before")
    assert old == symbols("actual") and len(old) == 2
    assert symbols("swapped") == [(a[0], b[1], b[2], a[3]) for a,b in zip(old, reversed(old))]
    assert symbols("rename") == [(a[0], a[1], a[2], b[3]) for a,b in zip(old, reversed(old))]
    print(report, end="")
