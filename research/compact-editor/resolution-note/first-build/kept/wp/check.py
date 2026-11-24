"""Rebuild both proofs against the same guarded native product and compare their checked types."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

from guards import guard_controls

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[5]
CASES = "176a0013b939a75106065d4df31522f0518ad6af"
SOURCE = "d237472b81cb14c265034a935a3cedfb105c6c6d"
KEPT = str(HERE.parent.relative_to(REPO))
STRICT = ["-DwarningAsError=true", "-DmaxHeartbeats=200000"]


def run(args, cwd, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise ValueError(f"{args} failed\n{result.stdout}")
    return result.stdout


def frozen(path):
    return subprocess.check_output(["git", "show", f"{CASES}:{KEPT}/{path}"], cwd=REPO)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(work, batteries):
    receipt = json.loads(frozen("proofs.json"))
    with TemporaryFile() as stream:
        subprocess.run(["git", "archive", SOURCE, "editor"], cwd=REPO, stdout=stream, check=True)
        stream.seek(0)
        with tarfile.open(fileobj=stream) as archive:
            archive.extractall(work, filter="data")
    ed = work/"editor"
    patch = work/"guarded.patch"
    patch.write_bytes(frozen("guarded.patch"))
    run(["git", "apply", patch], work)
    assert digest(ed/"Main.lean") == receipt["main_sha256"]
    if batteries:
        dest = ed/"proofs/.lake/packages/batteries"
        dest.parent.mkdir(parents=True)
        run(["git", "clone", "--shared", "--no-checkout", batteries, dest], work)
        run(["git", "checkout", "--detach", "4af7237d146261353907b06a01b6f3fc06cfa067"], dest)
        run(["git", "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries"], dest)
    run(["lake", "build", "patchelf"], ed)
    assert digest(ed/".lake/build/bin/patchelf") == receipt["native_sha256"]
    run(["lake", "-d", "proofs", "build", "+VersionFields", "+WheelStage"], ed)
    print("Reproduced guarded product", receipt["native_sha256"], flush=True)
    base = [ed/".lake/build/lib/lean", ed/"proofs/.lake/build/lib/lean",
            ed/"proofs/.lake/packages/batteries/.lake/build/lib/lean"]
    records = {}
    wheel = (ed/"proofs/WheelStage.lean").read_text()
    wheel_tail = wheel[wheel.index("def requested"):]
    for label in ("original", "wp"):
        area = work/label
        area.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [area, *base])))
        (area/"KeptWindows.lean").write_bytes(frozen("KeptWindows.lean") if label == "original"
                                               else (HERE/"KeptWindows.lean").read_bytes())
        replacement = (HERE/"RosterClient.lean").read_text().split("end Wheel\n")[0]
        (area/"WheelStage.lean").write_text(wheel if label == "original" else replacement + "\n" + wheel_tail)
        names = {"KeptWindows": ["CacheFlag.insertedSections", "CacheFlag.publishesSections"],
                 "WheelStage": ["Wheel.originalSpellings"]}
        for module, roots in names.items():
            source, binary = area/f"{module}.lean", area/f"{module}.olean"
            run(["lean", *STRICT, "-o", binary.name, source.name], area, env)
            if label == "original" and module == "KeptWindows":
                assert digest(binary) == receipt["oleans"]["KeptWindows"]
            command = ["leanchecker", "--fresh", module]
            run(command, area, env)
            checks = (HERE/"Types.lean.in").read_text().replace("MODULE_NAME", module)
            checks = checks.replace("ROOT_NAMES", ", ".join("``"+name for name in roots))
            (area/"Types.lean").write_text(checks)
            types = run(["lean", *STRICT, "Types.lean"], area, env).strip().splitlines()
            records[label,module] = dict(lines=len(source.read_bytes().splitlines()),
                                         olean_bytes=binary.stat().st_size, olean=digest(binary),
                                         types=types)
            print(label, module, records[label,module], flush=True)
    for join in ("", " +jp"):
        legacy = (HERE/"Legacy.lean").read_text().replace("mvcgen -elimLets", "mvcgen -elimLets" + join)
        source = work/"Legacy.lean"
        source.write_text(legacy)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, base)))
        attempt = subprocess.run(["lean", *STRICT, source.name], cwd=work, env=env,
                                 text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if (attempt.returncode != 1 or "has been deprecated" not in attempt.stdout or
                "maximum number of heartbeats (200000)" not in attempt.stdout):
            raise ValueError(attempt.stdout)
    for module in ("KeptWindows", "WheelStage"):
        assert records["original",module]["types"] == records["wp",module]["types"]
    assert guard_controls(work, ed, HERE/"KeptWindows.lean") == json.loads((HERE/"controls.json").read_text())
    return {f"{label}.{module}": result for (label,module), result in records.items()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batteries", type=Path)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    sdk = run(["lean", "--version"], REPO).strip()
    assert sdk == json.loads(frozen("proofs.json"))["sdk"]
    with TemporaryDirectory(prefix="patchelf-cache-wp-check-") as tmp:
        results = compare(Path(tmp), args.batteries)
    if args.record:
        (HERE/"results.json").write_text(json.dumps(results, indent=2) + "\n")
    assert results == json.loads((HERE/"results.json").read_text())
