"""Restore both installed cache-bearing originals and their counted operands."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REQUESTS = HERE.parent.parent / "new-spelling" / "fit-mapped-names" / "controls"


def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {digest}")
    return data


def recover(kind, entry, base, use_patch):
    if not use_patch:
        git = subprocess.run(
            ["git", "-C", str(HERE), "cat-file", "blob", entry["cachedGit"]],
            capture_output=True,
        )
        if git.returncode == 0:
            return checked(git.stdout, entry["cachedSHA256"])
    source = Path(base or entry["base"])
    checked(source.read_bytes(), entry["baseSHA256"])
    patch = checked((HERE / f"{kind}.zst").read_bytes(), entry["patchSHA256"])
    result = subprocess.run(
        ["zstd", "-qdc", "--long=27", f"--patch-from={source}", "-"],
        input=patch, capture_output=True, check=True,
    )
    return checked(result.stdout, entry["cachedSHA256"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new fixture directory")
    parser.add_argument("--cli-base", type=Path)
    parser.add_argument("--lib-base", type=Path)
    parser.add_argument("--from-store", action="store_true", help="apply the checked patches")
    args = parser.parse_args()
    prepared = {}
    for kind, entry in json.loads((HERE / "inputs.json").read_text()).items():
        image = recover(kind, entry, getattr(args, kind + "_base"), args.from_store)
        request = checked((REQUESTS / f"{kind}.request").read_bytes(), entry["requestSHA256"])
        prepared[kind] = (image, request)
    args.output.mkdir()
    for kind, (image, request) in prepared.items():
        target = args.output / f"{kind}-cached"
        target.write_bytes(image)
        target.chmod(0o755)
        directory = args.output / kind
        directory.mkdir()
        (directory / "request").write_bytes(request)


if __name__ == "__main__":
    main()
