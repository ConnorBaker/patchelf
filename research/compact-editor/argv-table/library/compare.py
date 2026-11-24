"""Compare stock Cmd.process with the two actual native command entries."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def display(data):
    return {"sha256": digest(data), "preview": data[:140].decode("ascii", "backslashreplace")}


parser = argparse.ArgumentParser()
for key in ["lean", "cli_lib", "cpp", "selected", "fixture"]:
    parser.add_argument(key, type=Path)
args = parser.parse_args()
probe = Path(__file__).with_name("CliProbe.lean")
cases = [
    [b"--print-rpath", b"file"],
    [b"--print-rpath", b"--print-rpath", b"file"],
    [b"--print-rpath", b"--", b"file"],
    [b"--print-rpath", b"--unknown"],
    [b"--print-rpath", b"--unknown\xff"],
    [b"--print-rpath", b"--unknown\xfe"],
    [b"--set-rpath=here", b"file"],
    [b"--set-rpath", b"@absent", b"--version"],
    [b"--version", b"--set-rpath", b"@absent"],
    [b"--version", b"--unknown"],
    [b"--set-rpath", b"--version"],
    [b"--set-rpath", b"", b"--print-rpath", b"file"],
    [b"--set-rpath", b"@raw", b"--print-rpath", b"file"],
]
fixture = args.fixture.read_bytes()
result = {
    "sha256": {k: digest(getattr(args, k).read_bytes()) for k in ["lean", "cpp", "selected", "fixture"]},
    "cli_probe_sha256": digest(probe.read_bytes()),
    "fixture": str(args.fixture),
    "cases": [],
}
env = os.environ | {"LANG": "C", "LC_ALL": "C", "LEAN_PATH": str(args.cli_lib.resolve())}
env.pop("PATCHELF_DEBUG", None)
with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "raw").write_bytes(b"dir/\xff")
    for words in cases:
        observed = {"argv_hex": [w.hex() for w in words]}
        for who in ["cpp", "selected", "cli", "cli_validate"]:
            (root / "file").write_bytes(fixture)
            cmd = [args.lean.resolve(), "--run", probe] if who.startswith("cli") else [getattr(args, who).resolve()]
            if who == "cli_validate":
                cmd.append("call-validate")
            p = subprocess.run(cmd + words, cwd=root, env=env, capture_output=True, check=False)
            after = (root / "file").read_bytes()
            observed[who] = {"status": p.returncode, "stdout": display(p.stdout), "stderr": display(p.stderr)}
            if not who.startswith("cli"):
                q = subprocess.run([cmd[0], "--print-rpath", "file"], cwd=root, env=env, capture_output=True, check=True)
                observed[who].update(file_sha256=digest(after), path_hex=q.stdout.hex())
        result["cases"].append(observed)
print(json.dumps(result, indent=2))
