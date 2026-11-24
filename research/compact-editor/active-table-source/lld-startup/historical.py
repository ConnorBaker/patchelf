"""Locate the AArch64 comparison executable used by the original LLD observations."""
from hashlib import sha256
from pathlib import Path

DIGEST = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"


def baseline(directory):
    archived = directory / "patchelf-dcf73c108"
    for path in (archived, directory / "patchelf"):
        if path.is_file() and sha256(path.read_bytes()).hexdigest() == DIGEST:
            return path
    # Fixture builders import this module even when they only use the new editor.
    return archived


BASELINE = baseline(Path(__file__).resolve().parents[4] / "editor/.lake/build/bin")
