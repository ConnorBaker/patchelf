"""Compare one change to the original width condition with the Nix reference scanner."""
from pathlib import Path
from unittest.mock import patch
import os
import subprocess
import sys
import tempfile

import retained


def check(directory, scanner):
    root = Path(directory)
    eligible = "1" * 31 + "a-retired"
    original_path = retained.BASE + ":/nix/store/" + eligible
    with patch.object(retained, "BASE", original_path):
        retained.prepare(root)
    (root / "Probe.lean").write_text(retained.PROBE)
    source = Path(__file__).with_name("FixedSpelling.lean").read_text()
    width = "name.size == original.2.size"
    assert source.count(width) == 1
    env = os.environ | {"PATH": str(retained.SDK) + ":" + os.defpath,
                        "LEAN_PATH": os.pathsep.join(map(str, [root, retained.ROOT / "editor/.lake/build/lib/lean",
                                                              retained.ROOT / "editor/proofs/.lake/packages/batteries/.lake/build/lib/lean"]))}
    for label, program in [("fixed", source), ("shorter", source.replace(width, "name.size ≤ original.2.size"))]:
        (root / "FixedSpelling.lean").write_text(program)
        subprocess.run(["lean", "-DwarningAsError=true", "-o", "FixedSpelling.olean", "FixedSpelling.lean"],
                       cwd=root, env=env, check=True)
        verdict = subprocess.check_output(["lean", "--run", "Probe.lean", "client.so", label + ".so"],
                                         cwd=root, env=env, text=True).strip()
        if label == "fixed":
            assert "equal-width" in verdict and not (root / "fixed.so").exists()
        else:
            assert not verdict
    subprocess.run([retained.EDITOR, "--set-rpath", retained.MOVED, "--replace-needed", retained.OLD, retained.NEW,
                    "--output", "selected.so", "client.so"], cwd=root, check=True)
    for name, live in [("client", True), ("shorter", True), ("selected", False)]:
        file = root / (name + ".so")
        got = subprocess.check_output([scanner, file, eligible], text=True).splitlines()
        assert got == ([eligible[:32]] if live else []), got
        path = subprocess.check_output(["readelf", "-Wd", file], text=True)
        assert "[" + (original_path if name == "client" else retained.MOVED) + "]" in path
        call = subprocess.check_output([sys.executable, "-c",
            "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).call())", file], text=True).strip()
        assert call == "35", call
        print(name, "eligible hashes", len(got), "call", call)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-nix-retirement-") as tmp:
        check(tmp, Path(sys.argv[1]).resolve())
