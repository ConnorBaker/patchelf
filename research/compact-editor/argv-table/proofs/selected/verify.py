"""Rebuild the old and new releases, compare all 33 types and exercise the ordinary file editor."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory, TemporaryFile

HERE = Path(__file__).resolve().parent
COMPACT = HERE.parents[2]
REPO = COMPACT.parents[1]
RELEASE = COMPACT / "resolution-note/repeat"
sys.path.insert(0, str(RELEASE))
import direct_release

BASE = "17b7f02a6a2aaf53c8f4bc74701d484c5f056f0a"
NEW = "d237472b81cb14c265034a935a3cedfb105c6c6d"
OLD_RECEIPT = RELEASE / "direct-retained-needed.json"
NEW_RECEIPT = RELEASE / "direct-shared-argv.json"
FIXTURES = ["tests/foo.c", "tests/no-rpath-prebuild",
            "research/production-cli-parity/interpreter-path/glibc-loader-alias/lookup.c"]
BATTERIES = "4af7237d146261353907b06a01b6f3fc06cfa067"


def run(*args, cwd=REPO, env=None):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise RuntimeError(f"{args} failed ({proc.returncode})\n{proc.stdout}")
    return proc.stdout


def build(revision, batteries, scanner):
    with TemporaryDirectory(prefix="patchelf-shared-argv-") as folder, TemporaryFile() as stream:
        subprocess.run(["git", "archive", revision, "editor", *FIXTURES], cwd=REPO, stdout=stream, check=True)
        stream.seek(0)
        with tarfile.open(fileobj=stream) as archive:
            archive.extractall(folder, filter="data")
        editor = Path(folder) / "editor"
        if batteries:
            dest = editor / "proofs/.lake/packages/batteries"
            dest.parent.mkdir(parents=True)
            run("git", "clone", "--shared", "--no-checkout", batteries, dest)
            run("git", "checkout", "--detach", BATTERIES, cwd=dest)
            run("git", "remote", "set-url", "origin", "https://github.com/leanprover-community/batteries", cwd=dest)
        warnings = set()
        for args in (("lake", "build", "patchelf"), ("./proofs/check",)):
            output = run(*args, cwd=editor)
            warnings.update(line for line in output.splitlines() if line.startswith("warning:"))
        print(revision[:9], "registered graph built and fresh-checked", flush=True)
        receipt_file = NEW_RECEIPT if revision == NEW and NEW_RECEIPT.exists() else OLD_RECEIPT
        data = direct_release.measurements(editor, revision, receipt_file)
        root_lines = run(sys.executable, "-B", HERE.parent / "root_types.py", editor).strip().splitlines()
        if len(root_lines) != 34 or not root_lines[-1].startswith("33 public roots,"):
            raise ValueError(root_lines)
        print(revision[:9], root_lines[-1], flush=True)
        owned = run("lake", "-d", "proofs", "env", "lean", HERE / "Owned.lean", cwd=editor).strip()
        print(revision[:9], owned, flush=True)
        changed = run("git", "diff", "--name-only", BASE, NEW, "--", "editor/proofs").splitlines()
        for name in changed:
            module = Path(name).name
            output = run("lake", "env", "lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000",
                         module, cwd=editor / "proofs")
            if output:
                print(revision[:9], module, output.strip(), flush=True)
        print(revision[:9], "ten proof modules re-elaborated at 200,000 heartbeats", flush=True)
        if revision == NEW:
            # The cold test sources look up pinned C++ blobs in the parent Git repository.
            git_dir = run("git", "rev-parse", "--absolute-git-dir").strip()
            scan_args = ["--nix-scanner", scanner] if scanner else []
            output = run(sys.executable, "-B", "tests/comparison.py", ".lake/build/bin/patchelf", *scan_args,
                         cwd=editor, env=dict(os.environ, GIT_DIR=git_dir))
            print(output, flush=True)
        return data, root_lines, sorted(warnings), owned


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batteries", type=Path, help="optional local clone containing the pinned release")
    parser.add_argument("--nix-scanner", type=Path, help="optional Nix scanForReferences driver")
    parser.add_argument("--record", action="store_true", help="initialize candidate receipt and root type list")
    args = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    old = json.loads(OLD_RECEIPT.read_text())
    sdk = run("lean", "--version").strip()
    if sdk != old["sdk"]:
        raise ValueError(sdk)
    with ThreadPoolExecutor(max_workers=2) as pool:
        baseline, candidate = pool.map(lambda rev: build(rev, args.batteries, args.nix_scanner), (BASE, NEW))
    for key, found in baseline[0].items():
        if old[key] != found:
            raise ValueError(f"baseline {key} changed: {found}")
    if baseline[1] != candidate[1] or baseline[0]["editor_sha256"] != candidate[0]["editor_sha256"]:
        raise ValueError("released binary or a public type changed")
    if baseline[2] != candidate[2]:
        raise ValueError(f"build warnings changed: {baseline[2]} / {candidate[2]}")
    print("Common warning inventory", baseline[2], flush=True)
    record = dict(commit=BASE, distribution=NEW, sdk=sdk, **candidate[0])
    roots = "\n".join(candidate[1]) + "\n"
    rendered = json.dumps(record, indent=2) + "\n"
    if len(rendered.splitlines()) != record["release_support"]["receipt"]:
        raise ValueError("release receipt line count changed")
    if args.record:
        NEW_RECEIPT.write_text(rendered)
        (HERE / "root-types.txt").write_text(roots)
    if record != json.loads(NEW_RECEIPT.read_text()) or roots != (HERE / "root-types.txt").read_text():
        raise ValueError("candidate release differs")
    print(json.dumps(record, indent=2))
    print(candidate[1][-1])


if __name__ == "__main__":
    main()
