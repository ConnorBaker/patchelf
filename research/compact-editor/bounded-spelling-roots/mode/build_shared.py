"""Rebuild the alternate command and its proof from pinned sources in a clean Lake package."""
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import io
import shutil
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "88c50dad0cc833b50bf22f5b4fe61c942e52c19f"
PROOFS = "ef6fa1e96fe89e131f7326568dc1e15a3c24b7f9"


def build(work, output):
    archive = subprocess.check_output(["git", "archive", BASE, "editor", "theory"], cwd=ROOT)
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        files.extractall(work, filter="data")
    theory = work / "theory"
    for name in ["research/denotation/tests/StableRoles.lean",
                 "research/compact-editor/bounded-spelling-roots/OriginalFitting.lean"]:
        (theory / Path(name).name).write_bytes(subprocess.check_output(["git", "show", f"{PROOFS}:{name}"], cwd=ROOT))
    patch = gzip.decompress((HERE / "shared.patch.gz").read_bytes())
    subprocess.run(["patch", "-s", "-p1"], input=patch, cwd=theory, check=True)
    subprocess.run(["lake", "build", "patchelf-theory"], cwd=theory, check=True)
    subprocess.run(["lake", "env", "lean", "-o", ".lake/build/lib/lean/StableRoles.olean", "StableRoles.lean"], cwd=theory, check=True)
    for proof in ["OriginalFitting.lean", "tests/AdditionSource.lean"]:
        subprocess.run(["lake", "env", "lean", proof], cwd=theory, check=True)
    shutil.copy2(theory / ".lake/build/bin/patchelf-theory", output)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="elf-mode-lake-") as work:
        build(Path(work), Path(sys.argv[1]).resolve())
