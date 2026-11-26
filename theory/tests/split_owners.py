"""One vn_file, independently elected runtime and section string tables."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import subprocess
import sys

from needed_wire import ENV, THEORY, run, tags

REPLAY = THEORY.parent / "research/production-cli-parity/after-runpath-frontier/needed-substitution/replay.py"


def inspect(file):
    return json.loads(run(sys.executable, REPLAY, "--inspect", file).stdout)


def check(work):
    root = Path(os.fsdecode(run(sys.executable, REPLAY, "--fixtures-only", "--out", work).stdout).strip())
    alpha = {"libalpha.so": "alpha.so"}
    both = alpha | {"libzebra.so": "zebra.so"}
    output = root / "edited"
    split, divergent = (root / f"{variant}-consumer" for variant in ["split", "divergent"])
    original = {p: inspect(p) for p in (split, divergent)}
    assert original[split]["runtime"] == original[divergent]["runtime"]
    assert original[split]["needed"] == original[divergent]["needed"]
    assert [r["filename"] for r in original[divergent]["section"]].count("libzebra.so") == 1
    unreadable = root / "unreadable-directory"
    raw = bytearray(divergent.read_bytes())
    raw[40:48] = (len(raw) + 4096).to_bytes(8, "little")
    unreadable.write_bytes(raw)
    unreadable.chmod(0o755)
    subprocess.run([unreadable], env=ENV | {"LD_LIBRARY_PATH": str(root/"original"), "LD_BIND_NOW": "1"}, check=True)
    for src, changes, allowed in [(split, alpha, True), (divergent, both, True),
                                  (divergent, alpha, False), (unreadable, both, False), (unreadable, alpha, False)]:
        output.write_bytes(b"previous publication")
        opts = [s for pair in changes.items() for s in pair]
        cmd = ["lake", "env", "lean", "--run", "tests/SplitOwners.lean", src, output, *opts]
        proc = subprocess.run(cmd, cwd=THEORY, env=ENV, capture_output=True)
        assert proc.returncode == int(not allowed) and not proc.stdout and not proc.stderr, (src, proc)
        if not allowed:
            assert output.read_bytes() == b"previous publication"
            continue
        fresh = inspect(output)
        assert fresh["needed"] == [changes.get(n, n) for n in original[src]["needed"]]
        for role in ("runtime", "section"):
            old = original[src][role]
            expected = [(changes.get(r["filename"], r["filename"]), r["aux"]) for r in old]
            assert [(r["filename"], r["aux"]) for r in fresh[role]] == expected
        output.chmod(0o755)
        subprocess.run([output], env=ENV | {"LD_LIBRARY_PATH": str(root/"suffix"), "LD_BIND_NOW": "1"}, check=True)
        print(src.name, [(r["filename"], s["filename"], r["index"])
                         for r, s in zip(fresh["runtime"], fresh["section"]) if r["filename"] == "alpha.so"])
    stripped = root / "stripped"
    raw[40:48] = bytes(8)
    raw[58:64] = bytes(6)
    stripped.write_bytes(raw)
    run("lake", "env", "lean", "--run", "tests/SplitOwners.lean", stripped, output, "libalpha.so", "alpha.so", cwd=THEORY)
    assert b"alpha.so" in tags(output)[0]
    output.chmod(0o755)
    subprocess.run([output], env=ENV | {"LD_LIBRARY_PATH": str(root/"suffix"), "LD_BIND_NOW": "1"}, check=True)
    print("One-sided edit refused for competing roots, succeeded after removing the section directory.")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-split-owner-") as tmp:
        check(Path(tmp))
