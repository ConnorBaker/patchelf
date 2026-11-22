"""Check the core-only formulation on the two pinned SDKs and actual package outputs."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def run(old, new, work):
    def lean(sdk, cmd, check=True):
        env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"], "LEAN_PATH": str(work)}
        return subprocess.run([sdk/cmd[0], *cmd[1:]], cwd=work, env=env,
                              text=True, capture_output=True, check=check)

    shutil.copyfile(HERE/"CoreInfix.lean", work/"CoreInfix.lean")
    failed = lean(old, ["lean", "CoreInfix.lean"], check=False)
    assert failed.returncode and "failed to synthesize instance" in failed.stdout and "Decidable" in failed.stdout
    proof = lean(new, ["lean", "-DwarningAsError=true", "-o", "CoreInfix.olean", "CoreInfix.lean"])
    assert "sorryAx" not in proof.stdout
    lean(new, ["leanchecker", "--fresh", "CoreInfix"])

    refs = json.loads((HERE.parent/"windows.json").read_bytes())
    store_key = Path(refs["overlap-115"]["references"][0]).name[:32]
    parent = json.loads(gzip.decompress((HERE.parents[1]/"verified.json.gz").read_bytes()))
    last = Path(parent["registered"]["last31-mask255"]["output"])
    late = work/"immutable-second-copy"
    late.write_bytes(last.read_bytes() + store_key.encode())
    cases = [("overlap", Path(refs["overlap-115"]["registered"]), 482, 191, "none"),
             ("separated", Path(refs["separated-115"]["registered"]), 482, 191, "some 51"),
             ("copy-at-eof", late, 456, 0, "none")]
    packages = json.loads((HERE.parent/"results.json").read_bytes())
    archives = json.loads((HERE.parent/"nar-cell/results.json").read_bytes())
    for variant in ["bare-True", 'name-True']:
        record = archives[variant]
        nar = work/variant
        nar.write_bytes(subprocess.check_output(["nix-store", "--dump", packages[variant]["package"]]))
        assert sha256(nar.read_bytes()).hexdigest() == record["source"]
        want = "none" if record["solution"] is None else f"some {record['solution']}"
        cases.append((variant, nar, record["cell"], 8, want))
    measured = {}
    for name, path, offset, mask, want in cases:
        answer, elapsed = lean(new, ["lean", "--run", str(HERE/"CoreRun.lean"), str(path), store_key,
                                     str(offset), str(mask)]).stdout.splitlines()
        assert answer == want
        measured[name] = (answer, int(elapsed))
    print(lean(old, ["lean", "--version"]).stdout.strip(), "missing decidable infix")
    print(lean(new, ["lean", "--version"]).stdout.strip(), proof.stdout.strip())
    print("compiler hashes", sha256((old/"lean").read_bytes()).hexdigest(), sha256((new/"lean").read_bytes()).hexdigest())
    print(json.dumps(measured, sort_keys=True))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("old_sdk_bin", type=Path)
    ap.add_argument("new_sdk_bin", type=Path)
    args = ap.parse_args()
    with TemporaryDirectory(prefix="lean-core-infix-") as scratch:
        run(args.old_sdk_bin.resolve(), args.new_sdk_bin.resolve(), Path(scratch))
