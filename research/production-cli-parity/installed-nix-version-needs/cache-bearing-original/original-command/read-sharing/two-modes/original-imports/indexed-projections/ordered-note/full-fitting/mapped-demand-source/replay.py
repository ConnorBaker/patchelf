"""Compile the selected fitting and control modules on a recovered full-fitting parent."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("sdk", type=Path)
parser.add_argument("repo", type=Path)
parser.add_argument("base", type=Path, help="recovered parent with src/ and lib/")
parser.add_argument("upper", type=Path, help="combined-support source and artifact directory")
parser.add_argument("--fixtures", type=Path, help="installed Nix inputs and request subdirectories")
args = parser.parse_args()
here = Path(__file__).resolve().parent
base, upper, sdk = (p.resolve() for p in (args.base, args.upper, args.sdk))
binding = json.loads(gzip.decompress((here / "bindings.json.gz").read_bytes()))
expected = json.loads((here / "results.json").read_text())
order = """LinkedNamesHeld VersionNameUse RoleDemandSource NeedRecordCells RuntimeRights
ElectedDemandRights CheckRoleCells FullProjectedRole InstalledRoles ShiftedRole""".split()

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def find(paths, label):
    return next((p for p in paths if p.is_file()), None) or sys_exit(label)

def sys_exit(label):
    raise SystemExit(f"missing {label}")

with tempfile.TemporaryDirectory(prefix="mapped-fit-role-") as scratch:
    work = Path(scratch)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,(work, upper, base / "lib"))))
    def run(command, **kwargs):
        return subprocess.run(command, cwd=work, env=env, check=True, **kwargs)
    for name in order:
        source = work / (name + ".lean")
        if name == "LinkedNamesHeld":
            original = here.parent / "fitting-rights" / source.name
            source.write_bytes(original.read_bytes())
            run(["patch", "-s", str(source), "-i", str(here / "visibility.patch")])
        elif name == "VersionNameUse":
            relative = "research/production-cli-parity/installed-nix-version-needs/new-spelling/runtime-version-offsets/occurrence-resources/concrete/VersionNameUse.lean"
            source.write_bytes((args.repo / relative).read_bytes())
        else:
            source.write_bytes((here / source.name).read_bytes())
        assert digest(source) == binding[name]["source"], name
        run([sdk / "bin/lean", "-DwarningAsError=true", "-o", name+".olean", source.name])
    for name, row in binding.items():
        rel = Path(*name.split("."))
        src = find([(p / rel).with_suffix(".lean") for p in (work,upper,base / "src")], name)
        obj = find([(p / rel).with_suffix(".olean") for p in (work,upper,base / "lib")], name)
        assert (digest(src),digest(obj)) == (row["source"],row["olean"]), name
        assert all(binding[p]["olean"] == pin for p,pin in row["direct"].items()), name
    for name in ("FullProjectedRole","ShiftedRole"):
        run([sdk / "bin/leanchecker", name])
    if args.fixtures:
        fixtures = args.fixtures.resolve()
        for name, pin in expected["inputs"].items():
            assert digest(fixtures / name) == pin, name
        for kind in ("cli","lib"):
            for mode in ("default","forced"):
                actual = run([sdk/"bin/lean","--run","InstalledRoles.lean",fixtures/(kind+"-cached"),
                              fixtures/kind/"request",mode],capture_output=True,text=True)
                assert actual.stdout.strip() == expected["runs"][kind+"-"+mode]
